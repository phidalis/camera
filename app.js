(() => {
  'use strict';

  // DOM Elements
  const video = document.getElementById('video');
  const canvas = document.getElementById('capture-canvas');
  const ctx = canvas.getContext('2d');
  const effectsCanvas = document.getElementById('effects-canvas');
  const gridOverlay = document.getElementById('grid-overlay');
  const focusRing = document.getElementById('focus-ring');
  const splash = document.getElementById('splash');
  const cameraView = document.getElementById('camera-view');
  const previewView = document.getElementById('preview-view');
  const previewImage = document.getElementById('preview-image');
  const toast = document.getElementById('toast');
  const countdownOverlay = document.getElementById('countdown-overlay');
  const countdownNumber = document.getElementById('countdown-number');
  const lastPhotoThumb = document.getElementById('last-photo-thumb');

  // State
  let stream = null;
  let facingMode = 'environment';
  let currentFilter = 'none';
  let currentEffect = 'none';
  let effectIntensity = 0.75;
  let timerDelay = 0;
  let showGrid = false;
  let gridType = '3x3';
  let resolution = 'medium';
  let photoFormat = 'jpeg';
  let quality = 92;
  let brightness = 100;
  let contrast = 100;
  let mirrorMode = true;
  let shutterSound = true;
  let currentMode = 'photo';
  let isCapturing = false;
  let photos = [];
  let videoTrack = null;
  let maxNativeZoom = 10;
  let minNativeZoom = 1;

  // Video recording state
  let isRecording = false;
  let mediaRecorder = null;
  let recordedChunks = [];
  let recordedBlob = null;
  let recordedVideoUrl = null;
  let recStartTime = 0;
  let recTimerInterval = null;

  // ============================================================
  // WEBGL EFFECTS ENGINE
  // ============================================================
  let gl = null;
  let effectProgram = null;
  let videoTexture = null;
  let effectTime = 0;
  let effectFrame = 0;
  let renderRunning = false;

  const VERT_SRC = `
    attribute vec2 a_pos;
    attribute vec2 a_uv;
    varying vec2 v_uv;
    void main() {
      v_uv = a_uv;
      gl_Position = vec4(a_pos, 0.0, 1.0);
    }
  `;

  // Fragment shaders for each effect
  const FRAG_SHADERS = {
    fire: `
      precision mediump float;
      varying vec2 v_uv;
      uniform sampler2D u_tex;
      uniform float u_time;
      uniform float u_intensity;
      uniform vec2 u_res;

      float hash(vec2 p) {
        return fract(sin(dot(p, vec2(127.1, 311.7))) * 43758.5453);
      }
      float noise(vec2 p) {
        vec2 i = floor(p);
        vec2 f = fract(p);
        f = f * f * (3.0 - 2.0 * f);
        float a = hash(i);
        float b = hash(i + vec2(1.0, 0.0));
        float c = hash(i + vec2(0.0, 1.0));
        float d = hash(i + vec2(1.0, 1.0));
        return mix(mix(a, b, f.x), mix(c, d, f.x), f.y);
      }
      float fbm(vec2 p) {
        float v = 0.0;
        float a = 0.5;
        for (int i = 0; i < 5; i++) {
          v += a * noise(p);
          p *= 2.0;
          a *= 0.5;
        }
        return v;
      }
      void main() {
        vec2 uv = v_uv;
        float t = u_time * 0.8;
        vec2 distortion = vec2(
          fbm(uv * 3.0 + t) - 0.5,
          fbm(uv * 3.0 + t + 10.0) - 0.5
        ) * 0.02 * u_intensity;
        vec4 col = texture2D(u_tex, uv + distortion);
        float flame = 0.0;
        for (int i = 0; i < 3; i++) {
          float fi = float(i);
          float y = uv.y + fi * 0.1;
          float n = fbm(vec2(uv.x * 4.0 + t * (1.0 + fi * 0.3), y * 2.0 - t * 0.5));
          flame += smoothstep(0.3 + fi * 0.1, 0.7, n) * (1.0 - fi * 0.2);
        }
        flame *= smoothstep(0.0, 0.3, uv.y);
        flame *= u_intensity;
        vec3 fireColor = mix(vec3(1.0, 0.1, 0.0), vec3(1.0, 0.8, 0.2), uv.y);
        vec3 result = mix(col.rgb, col.rgb + fireColor * flame * 0.6, flame);
        float ember = step(0.997, hash(floor(uv * u_res * 0.5) + floor(t * 3.0)));
        result += ember * vec3(1.0, 0.6, 0.1) * u_intensity;
        gl_FragColor = vec4(result, col.a);
      }
    `,
    neon: `
      precision mediump float;
      varying vec2 v_uv;
      uniform sampler2D u_tex;
      uniform float u_time;
      uniform float u_intensity;
      uniform vec2 u_res;

      void main() {
        vec2 uv = v_uv;
        vec2 px = 1.0 / u_res;
        vec4 c = texture2D(u_tex, uv);
        vec4 l = texture2D(u_tex, uv - vec2(px.x, 0.0));
        vec4 r = texture2D(u_tex, uv + vec2(px.x, 0.0));
        vec4 t = texture2D(u_tex, uv - vec2(0.0, px.y));
        vec4 b = texture2D(u_tex, uv + vec2(0.0, px.y));
        float gx = length(r.rgb) - length(l.rgb);
        float gy = length(b.rgb) - length(t.rgb);
        float edge = sqrt(gx * gx + gy * gy);
        edge = smoothstep(0.05, 0.2, edge);
        float t2 = u_time * 1.5;
        vec3 neonCol = vec3(
          0.5 + 0.5 * sin(t2 + uv.x * 3.0),
          0.5 + 0.5 * sin(t2 + uv.x * 3.0 + 2.094),
          0.5 + 0.5 * sin(t2 + uv.x * 3.0 + 4.189)
        );
        float glow = edge * (1.0 + 0.3 * sin(t2 * 2.0 + uv.y * 5.0));
        glow *= u_intensity;
        vec3 darkBg = c.rgb * 0.15;
        vec3 result = mix(darkBg, darkBg + neonCol * glow * 1.5, glow);
        result += neonCol * edge * 0.3 * u_intensity;
        gl_FragColor = vec4(result, 1.0);
      }
    `,
    rainbow: `
      precision mediump float;
      varying vec2 v_uv;
      uniform sampler2D u_tex;
      uniform float u_time;
      uniform float u_intensity;

      vec3 hsv2rgb(vec3 c) {
        vec4 K = vec4(1.0, 2.0/3.0, 1.0/3.0, 3.0);
        vec3 p = abs(fract(c.xxx + K.xyz) * 6.0 - K.www);
        return c.z * mix(K.xxx, clamp(p - K.xxx, 0.0, 1.0), c.y);
      }
      void main() {
        vec2 uv = v_uv;
        vec4 col = texture2D(u_tex, uv);
        float t = u_time * 0.3;
        float hue = fract(uv.y * 0.5 + uv.x * 0.3 + t);
        vec3 rainbow = hsv2rgb(vec3(hue, 0.7, 1.0));
        float wave = 0.5 + 0.5 * sin(uv.y * 10.0 + t * 3.0);
        float strength = u_intensity * wave * 0.4;
        vec3 result = mix(col.rgb, col.rgb + rainbow * strength, strength + 0.1);
        result = mix(result, result * (0.8 + rainbow * 0.4), u_intensity * 0.3);
        gl_FragColor = vec4(result, col.a);
      }
    `,
    glitch: `
      precision mediump float;
      varying vec2 v_uv;
      uniform sampler2D u_tex;
      uniform float u_time;
      uniform float u_intensity;
      uniform vec2 u_res;

      float rand(vec2 co) {
        return fract(sin(dot(co.xy, vec2(12.9898, 78.233))) * 43758.5453);
      }
      void main() {
        vec2 uv = v_uv;
        float t = u_time;
        float blockY = step(0.96, rand(vec2(floor(uv.y * 20.0), floor(t * 8.0))));
        float glitchStrength = blockY * u_intensity;
        vec2 offset = vec2(
          (rand(vec2(floor(t * 15.0), floor(uv.y * 30.0))) - 0.5) * 0.1 * glitchStrength,
          0.0
        );
        float scanline = 0.95 + 0.05 * sin(uv.y * u_res.y * 1.5);
        vec4 c;
        float rgbSplit = 0.003 * u_intensity * (1.0 + glitchStrength * 3.0);
        c.r = texture2D(u_tex, uv + offset + vec2(rgbSplit, 0.0)).r;
        c.g = texture2D(u_tex, uv + offset).g;
        c.b = texture2D(u_tex, uv + offset - vec2(rgbSplit, 0.0)).b;
        c.a = 1.0;
        c.rgb *= scanline;
        float noise = rand(uv * t) * 0.08 * u_intensity;
        c.rgb += noise;
        float tearLine = step(0.995, rand(vec2(floor(t * 6.0), 0.0)));
        float inTear = step(abs(uv.y - rand(vec2(floor(t * 6.0), 1.0))), 0.02 * tearLine);
        c.rgb = mix(c.rgb, vec3(0.0), inTear * u_intensity);
        gl_FragColor = c;
      }
    `,
    vignette: `
      precision mediump float;
      varying vec2 v_uv;
      uniform sampler2D u_tex;
      uniform float u_time;
      uniform float u_intensity;

      void main() {
        vec2 uv = v_uv;
        vec4 col = texture2D(u_tex, uv);
        vec2 center = vec2(0.5);
        float d = distance(uv, center);
        float vig = smoothstep(0.5, 0.2, d * (1.0 + u_intensity * 0.5));
        vec3 result = col.rgb * vig;
        vec2 ca = (uv - center) * 0.004 * u_intensity;
        float r = texture2D(u_tex, uv + ca).r;
        float b = texture2D(u_tex, uv - ca).b;
        result.r = mix(result.r, r, u_intensity * 0.6);
        result.b = mix(result.b, b, u_intensity * 0.6);
        result *= 1.0 + 0.1 * sin(u_time * 0.5) * u_intensity;
        gl_FragColor = vec4(result, col.a);
      }
    `,
    polaroid: `
      precision mediump float;
      varying vec2 v_uv;
      uniform sampler2D u_tex;
      uniform float u_time;
      uniform float u_intensity;

      void main() {
        vec2 uv = v_uv;
        vec4 col = texture2D(u_tex, uv);
        vec3 warm = vec3(1.05, 0.95, 0.85);
        vec3 result = col.rgb * mix(vec3(1.0), warm, u_intensity * 0.5);
        float gray = dot(result, vec3(0.299, 0.587, 0.114));
        result = mix(result, vec3(gray), u_intensity * 0.15);
        float leak = smoothstep(0.6, 0.0, uv.x) * smoothstep(0.6, 0.0, uv.y);
        leak *= 0.3 * u_intensity;
        result += vec3(1.0, 0.7, 0.3) * leak;
        float age = 1.0 - 0.1 * u_intensity;
        result *= age;
        result = pow(result, vec3(0.95));
        gl_FragColor = vec4(result, col.a);
      }
    `,
    noise: `
      precision mediump float;
      varying vec2 v_uv;
      uniform sampler2D u_tex;
      uniform float u_time;
      uniform float u_intensity;
      uniform vec2 u_res;

      float rand(vec2 co) {
        return fract(sin(dot(co.xy, vec2(12.9898, 78.233))) * 43758.5453);
      }
      void main() {
        vec2 uv = v_uv;
        vec4 col = texture2D(u_tex, uv);
        float t = u_time;
        float grain = (rand(uv * u_res + t * 100.0) - 0.5) * u_intensity * 0.3;
        vec3 result = col.rgb + grain;
        float scratch = 0.0;
        float sx = rand(vec2(floor(t * 2.0), 0.0));
        float sw = 0.002 * u_intensity;
        if (abs(uv.x - sx) < sw) {
          scratch = 0.15 * u_intensity * step(0.7, rand(vec2(floor(uv.y * 50.0), floor(t * 10.0))));
        }
        result += vec3(scratch);
        float dust = step(0.998, rand(floor(uv * u_res * 0.3) + floor(t * 5.0)));
        result += dust * u_intensity * 0.3;
        float contrast = 1.0 + 0.2 * u_intensity;
        result = (result - 0.5) * contrast + 0.5;
        gl_FragColor = vec4(clamp(result, 0.0, 1.0), col.a);
      }
    `,
    duotone: `
      precision mediump float;
      varying vec2 v_uv;
      uniform sampler2D u_tex;
      uniform float u_time;
      uniform float u_intensity;

      void main() {
        vec2 uv = v_uv;
        vec4 col = texture2D(u_tex, uv);
        float lum = dot(col.rgb, vec3(0.299, 0.587, 0.114));
        float t = u_time * 0.2;
        vec3 darkCol = vec3(
          0.1 + 0.05 * sin(t),
          0.05 + 0.05 * sin(t + 2.0),
          0.3 + 0.1 * sin(t + 4.0)
        );
        vec3 lightCol = vec3(
          1.0,
          0.6 + 0.2 * sin(t + 1.0),
          0.2 + 0.1 * sin(t + 3.0)
        );
        vec3 duo = mix(darkCol, lightCol, lum);
        vec3 result = mix(col.rgb, duo, u_intensity);
        gl_FragColor = vec4(result, col.a);
      }
    `,
    thermal: `
      precision mediump float;
      varying vec2 v_uv;
      uniform sampler2D u_tex;
      uniform float u_time;
      uniform float u_intensity;

      vec3 heatmap(float t) {
        vec3 c;
        if (t < 0.25) {
          c = mix(vec3(0.0, 0.0, 0.2), vec3(0.0, 0.0, 1.0), t * 4.0);
        } else if (t < 0.5) {
          c = mix(vec3(0.0, 0.0, 1.0), vec3(1.0, 0.0, 0.0), (t - 0.25) * 4.0);
        } else if (t < 0.75) {
          c = mix(vec3(1.0, 0.0, 0.0), vec3(1.0, 1.0, 0.0), (t - 0.5) * 4.0);
        } else {
          c = mix(vec3(1.0, 1.0, 0.0), vec3(1.0, 1.0, 1.0), (t - 0.75) * 4.0);
        }
        return c;
      }
      void main() {
        vec2 uv = v_uv;
        vec4 col = texture2D(u_tex, uv);
        float lum = dot(col.rgb, vec3(0.299, 0.587, 0.114));
        float t = u_time * 0.3;
        float noise = fract(sin(dot(floor(uv * 200.0), vec2(12.9898, 78.233))) * 43758.5453) * 0.02;
        float thermal = clamp(lum + noise, 0.0, 1.0);
        thermal = pow(thermal, 0.8 + 0.4 * sin(t));
        vec3 result = heatmap(thermal);
        float pulse = 1.0 + 0.05 * sin(t * 3.0);
        result *= pulse;
        float scanline = 0.95 + 0.05 * sin(uv.y * 400.0 + t * 10.0);
        result *= scanline;
        result = mix(col.rgb, result, u_intensity);
        gl_FragColor = vec4(result, col.a);
      }
    `,
    cyberpunk: `
      precision mediump float;
      varying vec2 v_uv;
      uniform sampler2D u_tex;
      uniform float u_time;
      uniform float u_intensity;
      uniform vec2 u_res;

      float rand(vec2 co) {
        return fract(sin(dot(co.xy, vec2(12.9898, 78.233))) * 43758.5453);
      }
      void main() {
        vec2 uv = v_uv;
        vec4 col = texture2D(u_tex, uv);
        float t = u_time;
        vec3 cyberCol = col.rgb;
        cyberCol.r = pow(cyberCol.r, 0.8) * 1.2;
        cyberCol.b = pow(cyberCol.b, 0.7) * 1.4;
        cyberCol.g *= 0.6;
        float scanline = 0.85 + 0.15 * sin(uv.y * u_res.y * 2.0 + t * 5.0);
        cyberCol *= scanline;
        float glitchLine = step(0.997, rand(vec2(floor(uv.y * 40.0), floor(t * 12.0))));
        vec2 shift = vec2(glitchLine * (rand(vec2(floor(t * 20.0), 0.0)) - 0.5) * 0.05, 0.0);
        vec4 shifted = texture2D(u_tex, uv + shift);
        cyberCol.r = mix(cyberCol.r, shifted.r * 1.5, glitchLine);
        cyberCol.b = mix(cyberCol.b, shifted.b * 1.5, glitchLine);
        float border = smoothstep(0.02, 0.0, abs(uv.x - 0.5) - 0.48);
        border += smoothstep(0.02, 0.0, abs(uv.y - 0.5) - 0.48);
        cyberCol += vec3(0.0, 1.0, 1.0) * border * 0.3 * sin(t * 2.0);
        float flicker = 1.0 - 0.03 * step(0.98, rand(vec2(floor(t * 30.0), 0.0)));
        cyberCol *= flicker;
        vec3 result = mix(col.rgb, cyberCol, u_intensity);
        gl_FragColor = vec4(result, col.a);
      }
    `,
    dreamscape: `
      precision mediump float;
      varying vec2 v_uv;
      uniform sampler2D u_tex;
      uniform float u_time;
      uniform float u_intensity;
      uniform vec2 u_res;

      vec3 blur9(sampler2D tex, vec2 uv, vec2 dir) {
        vec3 c = vec3(0.0);
        float weights[5] = float[](0.227027, 0.1945946, 0.1216216, 0.054054, 0.016216);
        c += texture2D(tex, uv).rgb * weights[0];
        for (int i = 1; i < 5; i++) {
          float w = weights[i];
          c += texture2D(tex, uv + dir * float(i)).rgb * w;
          c += texture2D(tex, uv - dir * float(i)).rgb * w;
        }
        return c;
      }
      void main() {
        vec2 uv = v_uv;
        vec4 col = texture2D(u_tex, uv);
        vec2 pixel = 1.0 / u_res;
        vec3 blurH = blur9(u_tex, uv, vec2(pixel.x * 3.0, 0.0));
        vec3 blurV = blur9(u_tex, uv, vec2(0.0, pixel.y * 3.0));
        vec3 blurred = (blurH + blurV) * 0.5;
        float t = u_time * 0.5;
        float wave = sin(uv.x * 3.0 + t) * cos(uv.y * 2.0 + t * 0.7) * 0.5 + 0.5;
        vec3 softGlow = col.rgb * (1.0 + wave * 0.15);
        vec3 dream = mix(col.rgb, blurred, 0.3 * u_intensity);
        dream = mix(dream, softGlow, 0.4 * u_intensity);
        float lum = dot(dream, vec3(0.299, 0.587, 0.114));
        dream += vec3(0.05, 0.02, 0.1) * u_intensity;
        dream = mix(dream, dream * vec3(1.05, 1.0, 1.1), u_intensity * 0.3);
        float vignette = smoothstep(0.8, 0.3, length(uv - 0.5));
        dream *= mix(1.0, vignette, u_intensity * 0.5);
        vec3 sparkle = vec3(0.0);
        float sp = step(0.998, rand(floor(uv * u_res * 0.5) + floor(t * 3.0)));
        sparkle = sp * vec3(0.8, 0.7, 1.0) * u_intensity;
        vec3 result = mix(col.rgb, dream + sparkle, u_intensity);
        gl_FragColor = vec4(result, col.a);
      }
    `,
    kaleidoscope: `
      precision mediump float;
      varying vec2 v_uv;
      uniform sampler2D u_tex;
      uniform float u_time;
      uniform float u_intensity;
      uniform vec2 u_res;

      void main() {
        vec2 uv = v_uv;
        vec2 center = vec2(0.5);
        vec2 d = uv - center;
        float angle = atan(d.y, d.x);
        float radius = length(d);
        float t = u_time * 0.2;
        float segments = 6.0;
        float segAngle = 6.28318 / segments;
        angle = mod(angle + t, segAngle);
        angle = abs(angle - segAngle * 0.5);
        vec2 rotated = vec2(cos(angle), sin(angle)) * radius;
        vec2 sampleUV = rotated + center;
        sampleUV = clamp(sampleUV, 0.001, 0.999);
        vec4 col = texture2D(u_tex, sampleUV);
        float edge = smoothstep(0.0, 0.005, min(abs(angle), abs(angle - segAngle * 0.5)));
        col.rgb *= mix(1.0, 0.6, (1.0 - edge) * u_intensity);
        float pulse = 1.0 + 0.1 * sin(t * 5.0) * u_intensity;
        col.rgb *= pulse;
        vec3 result = mix(texture2D(u_tex, uv).rgb, col.rgb, u_intensity);
        gl_FragColor = vec4(result, col.a);
      }
    `,
    sketch: `
      precision mediump float;
      varying vec2 v_uv;
      uniform sampler2D u_tex;
      uniform float u_time;
      uniform float u_intensity;
      uniform vec2 u_res;

      void main() {
        vec2 uv = v_uv;
        vec2 px = 1.0 / u_res;
        vec4 col = texture2D(u_tex, uv);
        float lum = dot(col.rgb, vec3(0.299, 0.587, 0.114));
        float tl = dot(texture2D(u_tex, uv + vec2(-px.x, -px.y)).rgb, vec3(0.299, 0.587, 0.114));
        float tc = dot(texture2D(u_tex, uv + vec2(0.0, -px.y)).rgb, vec3(0.299, 0.587, 0.114));
        float tr = dot(texture2D(u_tex, uv + vec2(px.x, -px.y)).rgb, vec3(0.299, 0.587, 0.114));
        float ml = dot(texture2D(u_tex, uv + vec2(-px.x, 0.0)).rgb, vec3(0.299, 0.587, 0.114));
        float mr = dot(texture2D(u_tex, uv + vec2(px.x, 0.0)).rgb, vec3(0.299, 0.587, 0.114));
        float bl = dot(texture2D(u_tex, uv + vec2(-px.x, px.y)).rgb, vec3(0.299, 0.587, 0.114));
        float bc = dot(texture2D(u_tex, uv + vec2(0.0, px.y)).rgb, vec3(0.299, 0.587, 0.114));
        float br = dot(texture2D(u_tex, uv + vec2(px.x, px.y)).rgb, vec3(0.299, 0.587, 0.114));
        float gx = -tl - 2.0*ml - bl + tr + 2.0*mr + br;
        float gy = -tl - 2.0*tc - tr + bl + 2.0*bc + br;
        float edge = sqrt(gx*gx + gy*gy);
        edge = smoothstep(0.05, 0.25, edge);
        float paper = fract(sin(dot(floor(uv * u_res * 0.3), vec2(12.9898, 78.233))) * 43758.5453) * 0.05;
        float sketch = 1.0 - edge + paper;
        vec3 sketchColor = vec3(sketch);
        float sepia = lum * 0.15;
        sketchColor += vec3(sepia + 0.02, sepia, sepia - 0.02) * u_intensity * 0.3;
        vec3 result = mix(col.rgb, sketchColor, u_intensity);
        gl_FragColor = vec4(result, col.a);
      }
    `,
    noir: `
      precision mediump float;
      varying vec2 v_uv;
      uniform sampler2D u_tex;
      uniform float u_time;
      uniform float u_intensity;
      uniform vec2 u_res;

      void main() {
        vec2 uv = v_uv;
        vec4 col = texture2D(u_tex, uv);
        float lum = dot(col.rgb, vec3(0.299, 0.587, 0.114));
        float contrast = 1.4;
        lum = (lum - 0.5) * contrast + 0.5;
        lum = clamp(lum, 0.0, 1.0);
        lum = smoothstep(0.1, 0.9, lum);
        vec3 noirCol = vec3(lum);
        float vignette = 1.0 - smoothstep(0.3, 0.85, length(uv - 0.5));
        noirCol *= mix(1.0, vignette, u_intensity * 0.8);
        float grain = (fract(sin(dot(uv * u_res + u_time * 50.0, vec2(12.9898, 78.233))) * 43758.5453) - 0.5) * 0.08;
        noirCol += grain * u_intensity;
        float t = u_time * 0.3;
        float flicker = 1.0 - 0.02 * sin(t * 7.0) * u_intensity;
        noirCol *= flicker;
        float warmth = 0.02 * u_intensity;
        noirCol += vec3(warmth, warmth * 0.5, 0.0);
        vec3 result = mix(col.rgb, noirCol, u_intensity);
        gl_FragColor = vec4(result, col.a);
      }
    `,
    comic: `
      precision mediump float;
      varying vec2 v_uv;
      uniform sampler2D u_tex;
      uniform float u_time;
      uniform float u_intensity;
      uniform vec2 u_res;

      float quantize(float v, float levels) {
        return floor(v * levels) / levels;
      }
      void main() {
        vec2 uv = v_uv;
        vec2 px = 1.0 / u_res;
        vec4 col = texture2D(u_tex, uv);
        float levels = 6.0 - u_intensity * 3.0;
        vec3 quantized = vec3(
          quantize(col.r, levels),
          quantize(col.g, levels),
          quantize(col.b, levels)
        );
        float lum = dot(col.rgb, vec3(0.299, 0.587, 0.114));
        float tl = dot(texture2D(u_tex, uv + vec2(-px.x, -px.y)).rgb, vec3(0.299, 0.587, 0.114));
        float tr = dot(texture2D(u_tex, uv + vec2(px.x, -px.y)).rgb, vec3(0.299, 0.587, 0.114));
        float bl = dot(texture2D(u_tex, uv + vec2(-px.x, px.y)).rgb, vec3(0.299, 0.587, 0.114));
        float br = dot(texture2D(u_tex, uv + vec2(px.x, px.y)).rgb, vec3(0.299, 0.587, 0.114));
        float edge = abs(tl - br) + abs(tr - bl);
        edge = smoothstep(0.1, 0.3, edge);
        vec3 inkColor = vec3(0.05, 0.05, 0.1);
        vec3 result = mix(col.rgb, quantized, u_intensity);
        result = mix(result, inkColor, edge * u_intensity * 0.8);
        result *= 1.1;
        gl_FragColor = vec4(result, col.a);
      }
    `,
    lomo: `
      precision mediump float;
      varying vec2 v_uv;
      uniform sampler2D u_tex;
      uniform float u_time;
      uniform float u_intensity;

      void main() {
        vec2 uv = v_uv;
        vec4 col = texture2D(u_tex, uv);
        vec3 result = col.rgb;
        result.r = pow(result.r, 0.85);
        result.g = pow(result.g, 0.95);
        result.b = pow(result.b, 1.15);
        result *= vec3(1.1, 1.05, 0.9);
        float vignette = smoothstep(0.8, 0.35, length(uv - 0.5));
        result *= mix(1.0, vignette, u_intensity * 0.7);
        float crossR = smoothstep(0.4, 0.0, abs(uv.x - 0.2)) * smoothstep(0.4, 0.0, abs(uv.y - 0.8));
        float crossB = smoothstep(0.5, 0.0, abs(uv.x - 0.85)) * smoothstep(0.5, 0.0, abs(uv.y - 0.15));
        result += vec3(1.0, 0.4, 0.1) * crossR * 0.25 * u_intensity;
        result += vec3(0.1, 0.3, 1.0) * crossB * 0.2 * u_intensity;
        float grain = (fract(sin(dot(uv * 500.0 + u_time * 10.0, vec2(12.9898, 78.233))) * 43758.5453) - 0.5) * 0.06;
        result += grain * u_intensity;
        result = mix(col.rgb, result, u_intensity);
        gl_FragColor = vec4(result, col.a);
      }
    `,
    none: `
      precision mediump float;
      varying vec2 v_uv;
      uniform sampler2D u_tex;
      uniform float u_intensity;
      void main() {
        gl_FragColor = texture2D(u_tex, v_uv);
      }
    `
  };

  function initWebGL() {
    try {
      gl = effectsCanvas.getContext('webgl', { alpha: false, premultipliedAlpha: false });
      if (!gl) return false;

      // Vertex buffer (fullscreen quad)
      const verts = new Float32Array([
        -1, -1,  0, 1,
         1, -1,  1, 1,
        -1,  1,  0, 0,
         1,  1,  1, 0,
      ]);
      const buf = gl.createBuffer();
      gl.bindBuffer(gl.ARRAY_BUFFER, buf);
      gl.bufferData(gl.ARRAY_BUFFER, verts, gl.STATIC_DRAW);

      // Video texture
      videoTexture = gl.createTexture();
      gl.bindTexture(gl.TEXTURE_2D, videoTexture);
      gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_WRAP_S, gl.CLAMP_TO_EDGE);
      gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_WRAP_T, gl.CLAMP_TO_EDGE);
      gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MIN_FILTER, gl.LINEAR);
      gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MAG_FILTER, gl.LINEAR);

      compileEffectProgram('none');
      return true;
    } catch (e) {
      console.error('WebGL init failed:', e);
      return false;
    }
  }

  function compileEffectProgram(effectName) {
    const fragSrc = FRAG_SHADERS[effectName] || FRAG_SHADERS.none;
    try {
      const vs = gl.createShader(gl.VERTEX_SHADER);
      gl.shaderSource(vs, VERT_SRC);
      gl.compileShader(vs);

      const fs = gl.createShader(gl.FRAGMENT_SHADER);
      gl.shaderSource(fs, fragSrc);
      gl.compileShader(fs);

      if (!gl.getShaderParameter(fs, gl.COMPILE_STATUS)) {
        console.error('Frag shader error:', gl.getShaderInfoLog(fs));
        return false;
      }

      if (effectProgram) gl.deleteProgram(effectProgram);
      effectProgram = gl.createProgram();
      gl.attachShader(effectProgram, vs);
      gl.attachShader(effectProgram, fs);
      gl.linkProgram(effectProgram);

      if (!gl.getProgramParameter(effectProgram, gl.LINK_STATUS)) {
        console.error('Program link error:', gl.getProgramInfoLog(effectProgram));
        return false;
      }

      gl.useProgram(effectProgram);

      // Bind attributes
      const aPos = gl.getAttribLocation(effectProgram, 'a_pos');
      const aUv = gl.getAttribLocation(effectProgram, 'a_uv');
      gl.enableVertexAttribArray(aPos);
      gl.enableVertexAttribArray(aUv);
      gl.vertexAttribPointer(aPos, 2, gl.FLOAT, false, 16, 0);
      gl.vertexAttribPointer(aUv, 2, gl.FLOAT, false, 16, 8);

      return true;
    } catch (e) {
      console.error('Shader compile error:', e);
      return false;
    }
  }

  function setEffect(name) {
    if (name === currentEffect) return;
    currentEffect = name;
    if (gl) compileEffectProgram(name);
  }

  function renderEffectFrame() {
    if (!gl || !effectProgram) return;

    // Size canvas to match video
    const vw = video.videoWidth;
    const vh = video.videoHeight;
    if (vw === 0 || vh === 0) return;

    if (effectsCanvas.width !== vw || effectsCanvas.height !== vh) {
      effectsCanvas.width = vw;
      effectsCanvas.height = vh;
      gl.viewport(0, 0, vw, vh);
    }

    // Upload video frame as texture
    gl.bindTexture(gl.TEXTURE_2D, videoTexture);
    gl.texImage2D(gl.TEXTURE_2D, 0, gl.RGBA, gl.RGBA, gl.UNSIGNED_BYTE, video);

    // Set uniforms
    gl.useProgram(effectProgram);
    const uTime = gl.getUniformLocation(effectProgram, 'u_time');
    const uIntensity = gl.getUniformLocation(effectProgram, 'u_intensity');
    const uRes = gl.getUniformLocation(effectProgram, 'u_res');
    if (uTime) gl.uniform1f(uTime, effectTime);
    if (uIntensity) gl.uniform1f(uIntensity, effectIntensity);
    if (uRes) gl.uniform2f(uRes, vw, vh);

    // Draw
    gl.drawArrays(gl.TRIANGLE_STRIP, 0, 4);
  }

  function startRenderLoop() {
    if (renderRunning) return;
    renderRunning = true;
    let lastTime = performance.now();

    function loop(now) {
      if (!renderRunning) return;
      const dt = (now - lastTime) / 1000;
      lastTime = now;
      effectTime += dt;
      effectFrame++;

      if (currentEffect !== 'none' && gl) {
        effectsCanvas.style.display = 'block';
        renderEffectFrame();
      } else {
        effectsCanvas.style.display = 'none';
      }

      requestAnimationFrame(loop);
    }
    requestAnimationFrame(loop);
  }

  function stopRenderLoop() {
    renderRunning = false;
  }

  const resolutionMap = {
    low: { width: 640, height: 480 },
    medium: { width: 1280, height: 720 },
    high: { width: 1920, height: 1080 },
    ultra: { width: 3840, height: 2160 }
  };

  // Initialize
  async function init() {
    try {
      initWebGL();
      startRenderLoop();
      await startCamera();
      loadPhotos();
      splash.classList.add('hidden');
      cameraView.classList.remove('hidden');
      applyMirrorMode();
      initZoomPresets();
    } catch (err) {
      console.error('Camera init error:', err);
      showToast('Camera access denied. Please allow camera permissions.');
      splash.querySelector('p').textContent = 'Camera access denied';
    }
  }

  function initZoomPresets() {
    document.querySelectorAll('.zoom-preset').forEach(btn => {
      const z = parseFloat(btn.dataset.zoom);
      if (z > maxNativeZoom) {
        btn.style.opacity = '0.5';
        btn.title = `Max native: ${maxNativeZoom}x`;
      }
    });
  }

  async function startCamera() {
    if (stream) {
      stream.getTracks().forEach(t => t.stop());
    }

    const res = resolutionMap[resolution];
    const isFront = facingMode === 'user';

    // Front cameras on mobile often can't handle high res; cap at 1280x720
    const maxW = isFront ? Math.min(res.width, 1280) : res.width;
    const maxH = isFront ? Math.min(res.height, 720) : res.height;

    const constraints = {
      video: {
        facingMode: { ideal: facingMode },
        width: { ideal: maxW, max: maxW },
        height: { ideal: maxH, max: maxH }
      },
      audio: false
    };

    stream = await navigator.mediaDevices.getUserMedia(constraints);
    video.srcObject = stream;

    // Wait for metadata so videoWidth/videoHeight are reliable
    await new Promise(resolve => {
      if (video.readyState >= 1) return resolve();
      video.addEventListener('loadedmetadata', resolve, { once: true });
    });
    await video.play();

    canvas.width = video.videoWidth || maxW;
    canvas.height = video.videoHeight || maxH;
    ctx.imageSmoothingEnabled = true;
    ctx.imageSmoothingQuality = 'high';

    // Detect native zoom capabilities
    videoTrack = stream.getVideoTracks()[0];
    detectNativeZoom();

    applyFilter();
    applyZoom();
    showToast(`${facingMode === 'environment' ? '📷 Rear' : '🤳 Front'} camera`);
  }

  function detectNativeZoom() {
    if (!videoTrack) return;
    try {
      const capabilities = videoTrack.getCapabilities ? videoTrack.getCapabilities() : {};
      if (capabilities.zoom) {
        minNativeZoom = capabilities.zoom.min || 1;
        maxNativeZoom = capabilities.zoom.max || 10;
      } else {
        minNativeZoom = 1;
        maxNativeZoom = 10;
      }
    } catch {
      minNativeZoom = 1;
      maxNativeZoom = 10;
    }
  }

  // Photo Capture
  function capturePhoto() {
    if (isCapturing) return;
    isCapturing = true;

    if (currentMode === 'timer' || timerDelay > 0) {
      const delay = timerDelay || 3;
      captureBtn.style.pointerEvents = 'none';
      startCountdown(delay, () => {
        doCapture();
        captureBtn.style.pointerEvents = '';
        updateModeIndicator();
      });
    } else if (currentMode === 'burst') {
      captureBtn.style.pointerEvents = 'none';
      captureBtn.classList.add('burst-active');
      burstCapture().then(() => {
        isCapturing = false;
        captureBtn.style.pointerEvents = '';
        captureBtn.classList.remove('burst-active');
        updateModeIndicator();
      });
    } else {
      showCaptureFlash();
      playShutterSound();
      setTimeout(() => doCapture(), 50);
    }
  }

  function showCaptureFlash() {
    const flash = document.createElement('div');
    flash.className = 'capture-flash';
    document.body.appendChild(flash);
    setTimeout(() => flash.remove(), 200);
  }

  function doCapture() {
    try {
      ctx.save();
      ctx.imageSmoothingEnabled = true;
      ctx.imageSmoothingQuality = 'high';

      if (facingMode === 'user' && mirrorMode) {
        ctx.translate(canvas.width, 0);
        ctx.scale(-1, 1);
      }

      // If WebGL effect is active, render from effects canvas (includes shader effect)
      if (currentEffect !== 'none' && gl && effectsCanvas.width > 0) {
        renderEffectFrame();
        if (currentFilter !== 'none') ctx.filter = getFilterCSS(currentFilter);
        ctx.drawImage(effectsCanvas, 0, 0, canvas.width, canvas.height);
      } else {
        if (currentFilter !== 'none') ctx.filter = getFilterCSS(currentFilter);
        ctx.drawImage(video, 0, 0, canvas.width, canvas.height);
      }

      // Apply brightness/contrast + selfie compensation only when a filter is active
      if (currentFilter !== 'none') {
        const selfieBoost = facingMode === 'user' ? 1.25 : 1.0;
        if (brightness !== 100 || contrast !== 100 || selfieBoost !== 1.0) {
          const imageData = ctx.getImageData(0, 0, canvas.width, canvas.height);
          const data = imageData.data;
          const bFactor = (brightness / 100) * selfieBoost;
          const cFactor = (contrast / 100) * 2 - 1;
          for (let i = 0; i < data.length; i += 4) {
            for (let c = 0; c < 3; c++) {
              let val = data[i + c];
              val = val * bFactor;
              val = ((val / 255 - 0.5) * (cFactor + 1) + 0.5) * 255;
              data[i + c] = Math.max(0, Math.min(255, val));
            }
          }
          ctx.putImageData(imageData, 0, 0);
        }
      }

      ctx.restore();

      const mimeType = `image/${photoFormat}`;
      const dataUrl = canvas.toDataURL(mimeType, quality / 100);

      const photo = {
        dataUrl,
        timestamp: Date.now(),
        filter: currentFilter,
        effect: currentEffect
      };
      photos.unshift(photo);
      savePhotos();
      updateThumbnail();

      previewImage.src = dataUrl;
      previewImage.classList.remove('hidden');
      previewVideo.classList.add('hidden');
      cameraView.classList.add('hidden');
      previewView.classList.remove('hidden');

      showToast('📸 Photo captured!');
    } catch (err) {
      console.error('Capture error:', err);
      showToast('Failed to capture photo');
    }

    isCapturing = false;
  }

  async function burstCapture() {
    const burstCount = 5;
    // Reset burst dots
    burstDots.forEach(d => d.classList.remove('captured'));

    for (let i = 0; i < burstCount; i++) {
      await new Promise(r => setTimeout(r, 150));
      playShutterSound();
      await new Promise(r => setTimeout(r, 50));
      doCaptureSilent();
      // Update progress dots
      if (burstDots[i]) {
        burstDots[i].classList.add('captured');
      }
    }
    showToast(`Burst: ${burstCount} photos captured!`);

    // Show last one
    if (photos.length > 0) {
      previewImage.src = photos[0].dataUrl;
      previewImage.classList.remove('hidden');
      previewVideo.classList.add('hidden');
      cameraView.classList.add('hidden');
      previewView.classList.remove('hidden');
    }
  }

  function doCaptureSilent() {
    try {
      ctx.save();
      ctx.imageSmoothingEnabled = true;
      ctx.imageSmoothingQuality = 'high';

      if (facingMode === 'user' && mirrorMode) {
        ctx.translate(canvas.width, 0);
        ctx.scale(-1, 1);
      }

      if (currentEffect !== 'none' && gl && effectsCanvas.width > 0) {
        renderEffectFrame();
        if (currentFilter !== 'none') ctx.filter = getFilterCSS(currentFilter);
        ctx.drawImage(effectsCanvas, 0, 0, canvas.width, canvas.height);
      } else {
        if (currentFilter !== 'none') ctx.filter = getFilterCSS(currentFilter);
        ctx.drawImage(video, 0, 0, canvas.width, canvas.height);
      }

      // Apply selfie brightness compensation only when a filter is active
      if (currentFilter !== 'none' && facingMode === 'user') {
        const imageData = ctx.getImageData(0, 0, canvas.width, canvas.height);
        const data = imageData.data;
        for (let i = 0; i < data.length; i += 4) {
          data[i]     = Math.min(255, data[i] * 1.25);
          data[i + 1] = Math.min(255, data[i + 1] * 1.25);
          data[i + 2] = Math.min(255, data[i + 2] * 1.25);
        }
        ctx.putImageData(imageData, 0, 0);
      }

      ctx.restore();

      const mimeType = `image/${photoFormat}`;
      const dataUrl = canvas.toDataURL(mimeType, quality / 100);
      photos.unshift({ dataUrl, timestamp: Date.now(), filter: currentFilter, effect: currentEffect });
      savePhotos();
      updateThumbnail();
    } catch (err) {
      console.error('Burst capture error:', err);
    }
  }

  // ============================================================
  // VIDEO RECORDING
  // ============================================================
  const recIndicator = document.getElementById('video-rec-indicator');
  const recTimeDisplay = document.getElementById('video-rec-time');
  const previewVideo = document.getElementById('preview-video');

  function getPreferredVideoMimeType() {
    const types = [
      'video/webm;codecs=vp9,opus',
      'video/webm;codecs=vp8,opus',
      'video/webm;codecs=vp9',
      'video/webm;codecs=vp8',
      'video/webm',
      'video/mp4;codecs=avc1',
      'video/mp4'
    ];
    for (const t of types) {
      if (MediaRecorder.isTypeSupported(t)) return t;
    }
    return '';
  }

  function startRecording() {
    if (!stream || isRecording) return;

    recordedChunks = [];
    recordedBlob = null;
    if (recordedVideoUrl) {
      URL.revokeObjectURL(recordedVideoUrl);
      recordedVideoUrl = null;
    }

    const mimeType = getPreferredVideoMimeType();
    const options = mimeType ? { mimeType, videoBitsPerSecond: 5000000 } : {};

    try {
      mediaRecorder = new MediaRecorder(stream, options);
    } catch (e) {
      console.error('MediaRecorder error:', e);
      showToast('Video recording not supported');
      return;
    }

    mediaRecorder.ondataavailable = (e) => {
      if (e.data && e.data.size > 0) recordedChunks.push(e.data);
    };

    mediaRecorder.onstop = () => {
      recordedBlob = new Blob(recordedChunks, { type: mediaRecorder.mimeType || 'video/webm' });
      recordedVideoUrl = URL.createObjectURL(recordedBlob);

      previewVideo.src = recordedVideoUrl;
      previewVideo.classList.remove('hidden');
      previewImage.classList.add('hidden');
      cameraView.classList.add('hidden');
      previewView.classList.remove('hidden');
      showToast('🎬 Video recorded!');
    };

    mediaRecorder.start(100);
    isRecording = true;
    recStartTime = Date.now();

    captureBtn.classList.add('recording');
    recIndicator.classList.remove('hidden');
    updateRecTimer();

    recTimerInterval = setInterval(updateRecTimer, 500);

    showToast('🔴 Recording...');
  }

  function stopRecording() {
    if (!isRecording || !mediaRecorder) return;
    clearInterval(recTimerInterval);
    mediaRecorder.stop();
    isRecording = false;
    captureBtn.classList.remove('recording');
    recIndicator.classList.add('hidden');
  }

  function updateRecTimer() {
    const elapsed = Math.floor((Date.now() - recStartTime) / 1000);
    const mins = String(Math.floor(elapsed / 60)).padStart(2, '0');
    const secs = String(elapsed % 60).padStart(2, '0');
    recTimeDisplay.textContent = `${mins}:${secs}`;
  }

  function downloadVideo() {
    if (!recordedBlob) return;
    const ext = (mediaRecorder.mimeType || '').includes('mp4') ? 'mp4' : 'webm';
    const link = document.createElement('a');
    link.href = recordedVideoUrl;
    link.download = `video_${Date.now()}.${ext}`;
    document.body.appendChild(link);
    link.click();
    document.body.removeChild(link);
    showToast('💾 Video saved!');
  }

  async function shareVideo() {
    if (!recordedBlob) return;
    if (navigator.share) {
      try {
        const ext = (mediaRecorder.mimeType || '').includes('mp4') ? 'mp4' : 'webm';
        const file = new File([recordedBlob], `video_${Date.now()}.${ext}`, { type: recordedBlob.type });
        await navigator.share({ files: [file] });
        showToast('📤 Shared!');
      } catch (err) {
        if (err.name !== 'AbortError') downloadVideo();
      }
    } else {
      downloadVideo();
    }
  }

  function handleCaptureClick() {
    if (currentMode === 'video') {
      if (isRecording) {
        stopRecording();
      } else {
        startRecording();
      }
    } else {
      capturePhoto();
    }
  }

  // Countdown
  function startCountdown(seconds, callback) {
    countdownOverlay.classList.remove('hidden');
    let count = seconds;
    countdownNumber.textContent = count;
    countdownNumber.style.animation = 'none';
    void countdownNumber.offsetWidth;
    countdownNumber.style.animation = 'countPop 0.5s ease-out';

    const interval = setInterval(() => {
      count--;
      if (count > 0) {
        countdownNumber.textContent = count;
        countdownNumber.style.animation = 'none';
        void countdownNumber.offsetWidth;
        countdownNumber.style.animation = 'countPop 0.5s ease-out';
      } else {
        clearInterval(interval);
        countdownOverlay.classList.add('hidden');
        playShutterSound();
        setTimeout(callback, 50);
      }
    }, 1000);
  }

  // Shutter Sound
  function playShutterSound() {
    if (!shutterSound) return;
    try {
      const audioCtx = new (window.AudioContext || window.webkitAudioContext)();
      const bufferSize = audioCtx.sampleRate * 0.08;
      const buffer = audioCtx.createBuffer(1, bufferSize, audioCtx.sampleRate);
      const data = buffer.getChannelData(0);
      for (let i = 0; i < bufferSize; i++) {
        const t = i / audioCtx.sampleRate;
        data[i] = (Math.random() * 2 - 1) * Math.exp(-t * 60) * 0.4;
      }
      const source = audioCtx.createBufferSource();
      source.buffer = buffer;
      source.connect(audioCtx.destination);
      source.start();
      source.onended = () => audioCtx.close();
    } catch (e) { /* audio not supported */ }
  }

  // Filters
  function getFilterCSS(filter) {
    const map = {
      none: 'none',
      grayscale: 'grayscale(100%)',
      sepia: 'sepia(80%)',
      vintage: 'sepia(30%) saturate(140%) contrast(90%) brightness(105%)',
      warm: 'sepia(15%) saturate(150%) brightness(105%)',
      cool: 'saturate(80%) hue-rotate(15deg) brightness(105%)',
      dramatic: 'contrast(150%) saturate(120%) brightness(90%)',
      invert: 'invert(100%)',
      saturate: 'saturate(200%) brightness(110%)',
      'hue-rotate': 'hue-rotate(180deg) saturate(130%)',
      posterize: 'contrast(200%) saturate(150%)',
      emboss: 'contrast(200%) brightness(110%)'
    };
    return map[filter] || 'none';
  }

  function applyFilter() {
    video.style.filter = getFilterCSS(currentFilter);
  }

  // Effects are now handled by WebGL shaders in the render loop

  // Grid
  function updateGrid() {
    gridOverlay.innerHTML = '';
    if (!showGrid) {
      gridOverlay.classList.add('hidden');
      document.getElementById('grid-badge').classList.add('hidden');
      return;
    }

    gridOverlay.classList.remove('hidden');
    document.getElementById('grid-badge').classList.remove('hidden');

    if (gridType === '3x3') {
      for (let i = 1; i <= 2; i++) {
        const h = document.createElement('div');
        h.className = 'grid-overlay-line h';
        h.style.top = `${(i / 3) * 100}%`;
        gridOverlay.appendChild(h);

        const v = document.createElement('div');
        v.className = 'grid-overlay-line v';
        v.style.left = `${(i / 3) * 100}%`;
        gridOverlay.appendChild(v);
      }
    } else if (gridType === 'golden') {
      const phi = 0.618;
      const positions = [phi, 1 - phi];
      positions.forEach(p => {
        const h = document.createElement('div');
        h.className = 'grid-overlay-golden-line h';
        h.style.cssText = `position:absolute;width:100%;height:1px;background:rgba(255,215,0,0.4);top:${p * 100}%;pointer-events:none;z-index:10;`;
        gridOverlay.appendChild(h);

        const v = document.createElement('div');
        v.style.cssText = `position:absolute;height:100%;width:1px;background:rgba(255,215,0,0.4);left:${p * 100}%;pointer-events:none;z-index:10;`;
        gridOverlay.appendChild(v);
      });
    }
  }

  // ============================================================
  // ZOOM SYSTEM - Enhanced with native API, smooth animation, pinch-to-zoom
  // ============================================================
  let targetZoom = 1;
  let currentZoom = 1;
  let zoomAnimFrame = null;
  let hudHideTimeout = null;
  let hudVisible = false;
  let zoomPresetsVisible = true;

  // Non-linear slider mapping: maps slider position 1-100 to zoom 1-100
  // Uses logarithmic scale for natural feel (1x-10x is fine control, 10x-100x is faster)
  function sliderToZoom(val) {
    // Map 1-100 slider to 1-100 zoom using log scale
    if (val <= 1) return 1;
    return Math.pow(10, (val - 1) / 99 * 2); // 10^0=1 to 10^2=100
  }

  function zoomToSlider(z) {
    // Inverse: map zoom 1-100 to slider 1-100
    if (z <= 1) return 1;
    return Math.log10(z) / 2 * 99 + 1;
  }

  // Apply zoom with smooth animation
  function applyZoom(smooth = false) {
    targetZoom = Math.max(minNativeZoom, Math.min(100, currentZoom));

    if (smooth) {
      if (zoomAnimFrame) cancelAnimationFrame(zoomAnimFrame);
      const startTime = performance.now();
      const startZoom = currentZoom;
      const diff = targetZoom - startZoom;
      const duration = Math.min(400, Math.abs(diff) * 15);

      function animate(time) {
        const elapsed = time - startTime;
        const progress = Math.min(elapsed / duration, 1);
        // Ease out cubic
        const eased = 1 - Math.pow(1 - progress, 3);
        const interpZoom = startZoom + diff * eased;

        applyZoomImmediate(interpZoom);

        if (progress < 1) {
          zoomAnimFrame = requestAnimationFrame(animate);
        } else {
          currentZoom = targetZoom;
          zoomAnimFrame = null;
        }
      }
      zoomAnimFrame = requestAnimationFrame(animate);
    } else {
      applyZoomImmediate(targetZoom);
      currentZoom = targetZoom;
    }

    updateZoomHUD();
    updateZoomPresets();
  }

  function applyZoomImmediate(z) {
    // 1. Try native hardware zoom first (best quality)
    applyNativeZoom(z);

    // 2. Apply CSS scale for remaining zoom beyond native max
    let cssScale = 1;
    if (z > maxNativeZoom) {
      cssScale = z / maxNativeZoom;
    }
    // 3. Also scale down when below minNativeZoom
    if (z < minNativeZoom) {
      cssScale = z / minNativeZoom;
    }

    video.classList.remove('zoom-transition');
    if (cssScale > 1.05 || cssScale < 0.95) {
      // Need smooth transition for pinch gestures
      video.classList.add('zoom-transition');
    }

    const mirror = (facingMode === 'user' && mirrorMode);
    video.style.transformOrigin = 'center center';
    video.style.transform = `${mirror ? 'scaleX(-1) ' : ''}scale(${cssScale})`;
  }

  function applyNativeZoom(z) {
    if (!videoTrack) return;
    try {
      // Clamp to native range
      const nativeZoom = Math.max(minNativeZoom, Math.min(maxNativeZoom, z));
      const advancedConstraints = { zoom: nativeZoom };
      videoTrack.applyConstraints({ advanced: [advancedConstraints] });
    } catch (e) {
      // Native zoom not supported, CSS fallback only
    }
  }

  function setZoom(val, smooth = true) {
    currentZoom = Math.max(minNativeZoom, Math.min(100, val));
    applyZoom(smooth);
  }

  function updateZoomHUD() {
    const display = document.getElementById('zoom-hud-level');
    const fill = document.getElementById('zoom-hud-fill');
    const thumb = document.getElementById('zoom-hud-thumb');
    const badge = document.getElementById('zoom-badge');
    const slider = document.getElementById('zoom-slider');
    const sliderVal = document.getElementById('zoom-value');

    const z = currentZoom;
    const label = z >= 10 ? `${Math.round(z)}x` : `${z.toFixed(1)}x`;

    if (display) display.textContent = label;
    if (badge) badge.textContent = label;
    if (sliderVal) sliderVal.textContent = label;

    // Update HUD bar
    const pct = ((z - 1) / 99) * 100;
    if (fill) fill.style.width = `${Math.max(0, Math.min(100, pct))}%`;
    if (thumb) thumb.style.left = `${Math.max(0, Math.min(100, pct))}%`;

    // Update slider position
    if (slider) {
      const sliderPos = zoomToSlider(z);
      slider.value = sliderPos;
    }

    // Show zoom badge when zoomed
    if (badge) {
      badge.classList.toggle('hidden', z <= 1.05);
    }
  }

  function updateZoomPresets() {
    document.querySelectorAll('.zoom-preset').forEach(btn => {
      const z = parseFloat(btn.dataset.zoom);
      btn.classList.toggle('active', Math.abs(currentZoom - z) < 0.5);
    });
  }

  function showZoomHUD() {
    const hud = document.getElementById('zoom-hud');
    const presets = document.getElementById('zoom-presets');
    if (hud) {
      hud.classList.remove('hidden');
      hudVisible = true;
    }
    if (presets) presets.classList.remove('fade-out');
    clearTimeout(hudHideTimeout);
    hudHideTimeout = setTimeout(hideZoomHUD, 2500);
  }

  function hideZoomHUD() {
    const hud = document.getElementById('zoom-hud');
    const presets = document.getElementById('zoom-presets');
    if (hud) {
      hud.classList.add('hidden');
      hudVisible = false;
    }
  }

  // ============================================================
  // PINCH-TO-ZOOM
  // ============================================================
  let pinchStartDist = 0;
  let pinchStartZoom = 1;
  let isPinching = false;

  function getTouchDistance(t1, t2) {
    const dx = t1.clientX - t2.clientX;
    const dy = t1.clientY - t2.clientY;
    return Math.sqrt(dx * dx + dy * dy);
  }

  document.getElementById('camera-view').addEventListener('touchstart', (e) => {
    // Don't intercept touches on interactive elements
    if (e.target.closest('.mode-btn, .filter-btn, .zoom-preset, .control-btn, .capture-btn, .icon-btn, .bottom-controls, .filter-strip-container, .top-bar')) return;

    // Double-tap detection
    if (e.touches.length === 1 && !isPinching) {
      const now = Date.now();
      const touch = e.touches[0];
      if (window._lastTap && (now - window._lastTap) < 300) {
        // Double tap detected - toggle zoom
        handleDoubleTap(touch.clientX, touch.clientY);
        window._lastTap = 0;
        return;
      }
      window._lastTap = now;
    }

    if (e.touches.length === 2) {
      isPinching = true;
      pinchStartDist = getTouchDistance(e.touches[0], e.touches[1]);
      pinchStartZoom = currentZoom;
      showZoomHUD();
      e.preventDefault();
    }
  }, { passive: false });

  document.getElementById('camera-view').addEventListener('touchmove', (e) => {
    if (isPinching && e.touches.length === 2) {
      const dist = getTouchDistance(e.touches[0], e.touches[1]);
      const scale = dist / pinchStartDist;
      let newZoom = pinchStartZoom * scale;

      // Haptic-style snap at common zoom levels
      const snaps = [1, 2, 5, 10, 20, 50];
      for (const s of snaps) {
        if (Math.abs(newZoom - s) < 0.3) {
          newZoom = s;
          break;
        }
      }

      newZoom = Math.max(minNativeZoom, Math.min(100, newZoom));
      currentZoom = newZoom;
      applyZoom(false);
      showZoomHUD();
      e.preventDefault();
    }
  }, { passive: false });

  document.getElementById('camera-view').addEventListener('touchend', (e) => {
    if (isPinching && e.touches.length < 2) {
      isPinching = false;
      // Snap to nearest preset if close
      const snaps = [1, 2, 5, 10, 20, 50, 100];
      for (const s of snaps) {
        if (Math.abs(currentZoom - s) < 1 && s >= minNativeZoom && s <= maxNativeZoom) {
          setZoom(s, true);
          break;
        }
      }
    }
  });

  // Double-tap to zoom
  let doubleTapTarget = 1;
  function handleDoubleTap(x, y) {
    const presets = [1, 2, 5, 10];
    const currentIdx = presets.findIndex(p => Math.abs(currentZoom - p) < 0.5);
    let nextIdx = currentIdx >= 0 ? (currentIdx + 1) % presets.length : 1;

    // Only use presets within native zoom range for best quality
    let target = presets[nextIdx];
    if (target > maxNativeZoom) {
      target = maxNativeZoom;
    }

    // If we're already at max, go back to 1x
    if (Math.abs(currentZoom - target) < 0.5) {
      target = 1;
    }

    showZoomHUD();
    setZoom(target, true);
  }

  // ============================================================
  // SCROLL WHEEL ZOOM (Desktop)
  // ============================================================
  let wheelZoomTimeout = null;
  document.getElementById('camera-view').addEventListener('wheel', (e) => {
    e.preventDefault();
    const delta = -e.deltaY * 0.003;
    let newZoom = currentZoom * (1 + delta);
    newZoom = Math.max(minNativeZoom, Math.min(100, newZoom));
    currentZoom = newZoom;
    applyZoom(false);
    showZoomHUD();

    clearTimeout(wheelZoomTimeout);
    wheelZoomTimeout = setTimeout(() => {
      // Snap to nearest preset after wheel stops
      const snaps = [1, 2, 5, 10, 20, 50, 100];
      let closest = snaps[0];
      let minDist = Infinity;
      for (const s of snaps) {
        if (s >= minNativeZoom && s <= maxNativeZoom) {
          const d = Math.abs(currentZoom - s);
          if (d < minDist) { minDist = d; closest = s; }
        }
      }
      if (minDist < 1) setZoom(closest, true);
    }, 300);
  }, { passive: false });

  // ============================================================
  // ZOOM PRESET BUTTONS
  // ============================================================
  document.getElementById('zoom-presets').addEventListener('click', (e) => {
    const btn = e.target.closest('.zoom-preset');
    if (!btn) return;
    const z = parseFloat(btn.dataset.zoom);
    if (z > maxNativeZoom) {
      showToast(`Max native zoom: ${maxNativeZoom}x`);
    }
    showZoomHUD();
    setZoom(z, true);
  });

  // ============================================================
  // ZOOM SLIDER (Settings)
  // ============================================================
  document.getElementById('zoom-slider').addEventListener('input', (e) => {
    const sliderVal = parseFloat(e.target.value);
    const z = sliderToZoom(sliderVal);
    currentZoom = z;
    applyZoom(false);
    updateZoomHUD();
    showZoomHUD();
  });

  function applyMirrorMode() {
    // Mirror is handled by applyZoomImmediate via the transform
    applyZoom(false);
  }

  // Save/Load photos from localStorage
  function savePhotos() {
    try {
      // Only keep last 20 photos
      const toSave = photos.slice(0, 20);
      localStorage.setItem('camera-photos', JSON.stringify(toSave));
    } catch (e) {
      console.warn('Storage full, clearing old photos');
      photos = photos.slice(0, 5);
      try { localStorage.setItem('camera-photos', JSON.stringify(photos)); } catch {}
    }
  }

  function loadPhotos() {
    try {
      const saved = localStorage.getItem('camera-photos');
      if (saved) {
        photos = JSON.parse(saved);
        updateThumbnail();
      }
    } catch {}
  }

  function updateThumbnail() {
    if (photos.length > 0) {
      lastPhotoThumb.innerHTML = `<img src="${photos[0].dataUrl}" alt="Last photo">`;
    }
  }

  // Download
  function downloadPhoto() {
    if (photos.length === 0) return;
    const photo = photos[0];
    const link = document.createElement('a');
    link.href = photo.dataUrl;
    link.download = `camera_${Date.now()}.${photoFormat}`;
    document.body.appendChild(link);
    link.click();
    document.body.removeChild(link);
    showToast('💾 Photo saved to device!');
  }

  // Share
  async function sharePhoto() {
    if (photos.length === 0) return;
    const photo = photos[0];

    if (navigator.share) {
      try {
        const blob = await (await fetch(photo.dataUrl)).blob();
        const file = new File([blob], `camera_${Date.now()}.${photoFormat}`, { type: `image/${photoFormat}` });
        await navigator.share({ files: [file] });
        showToast('📤 Shared!');
      } catch (err) {
        if (err.name !== 'AbortError') {
          downloadPhoto();
        }
      }
    } else {
      downloadPhoto();
    }
  }

  // Toast
  function showToast(msg) {
    toast.textContent = msg;
    toast.classList.remove('hidden');
    clearTimeout(toast._timeout);
    toast._timeout = setTimeout(() => toast.classList.add('hidden'), 2000);
  }

  // Event Listeners
  document.getElementById('btn-capture').addEventListener('click', handleCaptureClick);

  document.getElementById('btn-flip').addEventListener('click', async () => {
    if (isRecording) stopRecording();
    facingMode = facingMode === 'environment' ? 'user' : 'environment';
    await startCamera();
    applyMirrorMode();
  });

  // Filter strip
  document.getElementById('filter-strip').addEventListener('click', (e) => {
    const btn = e.target.closest('.filter-btn');
    if (!btn) return;
    document.querySelectorAll('.filter-btn').forEach(b => b.classList.remove('active'));
    btn.classList.add('active');
    currentFilter = btn.dataset.filter;
    applyFilter();
  });

  // Mode buttons
  const captureBtn = document.getElementById('btn-capture');
  const modeIndicator = document.getElementById('mode-indicator');
  const modeIndicatorText = document.getElementById('mode-indicator-text');
  const burstProgress = document.getElementById('burst-progress');
  const burstDots = burstProgress.querySelectorAll('.burst-dot');

  function updateModeIndicator() {
    if (isRecording) {
      modeIndicatorText.textContent = 'REC';
      modeIndicator.classList.remove('hidden');
      modeIndicator.classList.add('visible');
      return;
    }
    if (currentMode === 'video') {
      modeIndicatorText.textContent = 'VIDEO MODE';
      modeIndicator.classList.remove('hidden');
      modeIndicator.classList.add('visible');
      captureBtn.classList.remove('burst-mode', 'timer-mode');
      burstProgress.classList.remove('visible');
    } else if (currentMode === 'burst') {
      modeIndicatorText.textContent = 'BURST MODE';
      modeIndicator.classList.remove('hidden');
      modeIndicator.classList.add('visible');
      captureBtn.classList.add('burst-mode');
      captureBtn.classList.remove('timer-mode');
      burstProgress.classList.add('visible');
      // Reset burst dots
      burstDots.forEach(d => d.classList.remove('captured'));
    } else if (currentMode === 'timer' || timerDelay > 0) {
      const delay = timerDelay || 3;
      modeIndicatorText.textContent = `TIMER ${delay}s`;
      modeIndicator.classList.remove('hidden');
      modeIndicator.classList.add('visible');
      captureBtn.classList.add('timer-mode');
      captureBtn.classList.remove('burst-mode');
      burstProgress.classList.remove('visible');
    } else {
      modeIndicator.classList.remove('visible');
      modeIndicator.classList.add('hidden');
      captureBtn.classList.remove('burst-mode', 'timer-mode');
      burstProgress.classList.remove('visible');
    }
  }

  document.querySelectorAll('.mode-btn').forEach(btn => {
    btn.addEventListener('click', (e) => {
      e.stopPropagation();
      if (isRecording) stopRecording();
      document.querySelectorAll('.mode-btn').forEach(b => b.classList.remove('active'));
      btn.classList.add('active');
      currentMode = btn.dataset.mode;
      updateModeIndicator();
    });

    // Ensure touch events work on Android
    btn.addEventListener('touchend', (e) => {
      e.stopPropagation();
      btn.click();
    });
  });

  // Initial mode indicator
  updateModeIndicator();

  // Gallery
  document.getElementById('btn-gallery').addEventListener('click', () => {
    if (photos.length > 0) {
      previewImage.src = photos[0].dataUrl;
      previewImage.classList.remove('hidden');
      previewVideo.classList.add('hidden');
      cameraView.classList.add('hidden');
      previewView.classList.remove('hidden');
    } else {
      showToast('No photos yet');
    }
  });

  // Back from preview
  document.getElementById('btn-back').addEventListener('click', () => {
    previewVideo.src = '';
    previewVideo.classList.add('hidden');
    previewImage.classList.add('hidden');
    previewView.classList.add('hidden');
    cameraView.classList.remove('hidden');
  });

  // Delete
  document.getElementById('btn-delete').addEventListener('click', () => {
    if (recordedVideoUrl) {
      URL.revokeObjectURL(recordedVideoUrl);
      recordedVideoUrl = null;
      recordedBlob = null;
      recordedChunks = [];
      previewVideo.src = '';
      previewVideo.classList.add('hidden');
      previewImage.classList.add('hidden');
    } else {
      photos.shift();
      savePhotos();
      updateThumbnail();
    }
    previewView.classList.add('hidden');
    cameraView.classList.remove('hidden');
    showToast('🗑️ Deleted');
  });

  // Download
  document.getElementById('btn-download').addEventListener('click', () => {
    if (recordedBlob) downloadVideo();
    else downloadPhoto();
  });

  // Share
  document.getElementById('btn-share').addEventListener('click', () => {
    if (recordedBlob) shareVideo();
    else sharePhoto();
  });

  // Settings
  document.getElementById('btn-settings').addEventListener('click', () => {
    document.getElementById('settings-panel').classList.remove('hidden');
  });
  document.getElementById('btn-close-settings').addEventListener('click', () => {
    document.getElementById('settings-panel').classList.add('hidden');
  });

  // Settings options
  document.querySelectorAll('[data-timer]').forEach(btn => {
    btn.addEventListener('click', () => {
      document.querySelectorAll('[data-timer]').forEach(b => b.classList.remove('active'));
      btn.classList.add('active');
      timerDelay = parseInt(btn.dataset.timer);
      document.getElementById('timer-badge').textContent = `${timerDelay}s`;
      document.getElementById('timer-badge').classList.toggle('hidden', timerDelay === 0);
      updateModeIndicator();
    });
  });

  document.querySelectorAll('[data-grid]').forEach(btn => {
    btn.addEventListener('click', () => {
      document.querySelectorAll('[data-grid]').forEach(b => b.classList.remove('active'));
      btn.classList.add('active');
      showGrid = btn.dataset.grid !== 'off';
      gridType = btn.dataset.grid;
      updateGrid();
    });
  });

  document.querySelectorAll('[data-res]').forEach(btn => {
    btn.addEventListener('click', async () => {
      document.querySelectorAll('[data-res]').forEach(b => b.classList.remove('active'));
      btn.classList.add('active');
      resolution = btn.dataset.res;
      document.getElementById('resolution-badge').textContent = btn.textContent;
      await startCamera();
    });
  });

  document.querySelectorAll('[data-format]').forEach(btn => {
    btn.addEventListener('click', () => {
      document.querySelectorAll('[data-format]').forEach(b => b.classList.remove('active'));
      btn.classList.add('active');
      photoFormat = btn.dataset.format;
    });
  });

  document.querySelectorAll('[data-mirror]').forEach(btn => {
    btn.addEventListener('click', () => {
      document.querySelectorAll('[data-mirror]').forEach(b => b.classList.remove('active'));
      btn.classList.add('active');
      mirrorMode = btn.dataset.mirror === 'on';
      applyMirrorMode();
    });
  });

  document.querySelectorAll('[data-shutter]').forEach(btn => {
    btn.addEventListener('click', () => {
      document.querySelectorAll('[data-shutter]').forEach(b => b.classList.remove('active'));
      btn.classList.add('active');
      shutterSound = btn.dataset.shutter === 'on';
    });
  });

  // Sliders
  document.getElementById('quality-slider').addEventListener('input', (e) => {
    quality = parseInt(e.target.value);
    document.getElementById('quality-value').textContent = `${quality}%`;
  });

  document.getElementById('brightness-slider').addEventListener('input', (e) => {
    brightness = parseInt(e.target.value);
    document.getElementById('brightness-value').textContent = `${brightness}%`;
    video.style.filter = `${getFilterCSS(currentFilter)} brightness(${brightness}%) contrast(${contrast}%)`;
  });

  document.getElementById('contrast-slider').addEventListener('input', (e) => {
    contrast = parseInt(e.target.value);
    document.getElementById('contrast-value').textContent = `${contrast}%`;
    video.style.filter = `${getFilterCSS(currentFilter)} brightness(${brightness}%) contrast(${contrast}%)`;
  });

  // Effects panel
  document.getElementById('btn-effects').addEventListener('click', () => {
    document.getElementById('effects-panel').classList.remove('hidden');
  });
  document.getElementById('btn-close-effects').addEventListener('click', () => {
    document.getElementById('effects-panel').classList.add('hidden');
  });

  document.querySelectorAll('.effect-item').forEach(item => {
    item.addEventListener('click', () => {
      const effect = item.dataset.effect;
      if (currentEffect === effect) {
        setEffect('none');
        item.classList.remove('active-effect');
        showToast('Effect removed');
      } else {
        document.querySelectorAll('.effect-item').forEach(i => i.classList.remove('active-effect'));
        item.classList.add('active-effect');
        setEffect(effect);
        showToast(`✨ ${item.querySelector('.effect-name').textContent} applied`);
      }
    });
  });

  // Effect intensity slider
  document.getElementById('effect-intensity').addEventListener('input', (e) => {
    effectIntensity = parseInt(e.target.value) / 100;
    document.getElementById('effect-intensity-value').textContent = `${parseInt(e.target.value)}%`;
  });

  // Tap to focus (but not during pinch or double-tap, or on interactive elements)
  document.getElementById('camera-view').addEventListener('click', (e) => {
    if (isPinching) return;
    if (e.target.closest('.mode-btn, .filter-btn, .zoom-preset, .control-btn, .capture-btn, .icon-btn, .bottom-controls, .filter-strip-container, .top-bar')) return;
    const rect = video.getBoundingClientRect();
    const x = e.clientX - rect.left;
    const y = e.clientY - rect.top;

    focusRing.style.left = `${x - 40}px`;
    focusRing.style.top = `${y - 40}px`;
    focusRing.classList.remove('hidden');
    setTimeout(() => focusRing.classList.add('hidden'), 600);
  });

  // Keyboard shortcut
  document.addEventListener('keydown', (e) => {
    if (e.code === 'Space' && !e.repeat) {
      e.preventDefault();
      handleCaptureClick();
    }
  });

  // Start
  init();

  // Handle deep link parameters
  const urlParams = new URLSearchParams(window.location.search);
  const actionParam = urlParams.get('action');
  const modeParam = urlParams.get('mode');
  if (modeParam === 'burst') {
    currentMode = 'burst';
    document.querySelectorAll('.mode-btn').forEach(b => b.classList.remove('active'));
    const burstBtn = document.querySelector('.mode-btn[data-mode="burst"]');
    if (burstBtn) burstBtn.classList.add('active');
    setTimeout(updateModeIndicator, 500);
  } else if (modeParam === 'timer') {
    currentMode = 'timer';
    if (timerDelay === 0) timerDelay = 3;
    document.querySelectorAll('.mode-btn').forEach(b => b.classList.remove('active'));
    const timerBtn = document.querySelector('.mode-btn[data-mode="timer"]');
    if (timerBtn) timerBtn.classList.add('active');
    document.getElementById('timer-badge').textContent = `${timerDelay}s`;
    document.getElementById('timer-badge').classList.remove('hidden');
    setTimeout(updateModeIndicator, 500);
  } else if (modeParam === 'video') {
    currentMode = 'video';
    document.querySelectorAll('.mode-btn').forEach(b => b.classList.remove('active'));
    const videoBtn = document.querySelector('.mode-btn[data-mode="video"]');
    if (videoBtn) videoBtn.classList.add('active');
    setTimeout(updateModeIndicator, 500);
  }
  if (actionParam === 'capture') {
    setTimeout(() => capturePhoto(), 1000);
  }

  // ============================================================
  // PWA - Service Worker Registration
  // ============================================================
  if ('serviceWorker' in navigator) {
    window.addEventListener('load', async () => {
      try {
        const swPath = new URL('sw.js', window.location.href).pathname;
        const reg = await navigator.serviceWorker.register(swPath);
        console.log('SW registered:', reg.scope);

        // Check for updates every hour
        setInterval(() => reg.update(), 60 * 60 * 1000);

        // Check for updates when tab becomes visible again (user returns)
        document.addEventListener('visibilitychange', () => {
          if (document.visibilityState === 'visible') reg.update();
        });

        // Listen for SW update notifications
        navigator.serviceWorker.addEventListener('message', (event) => {
          if (event.data && event.data.type === 'SW_UPDATED') {
            window.location.reload();
          }
        });
      } catch (err) {
        console.log('SW registration failed:', err);
      }
    });
  }

  // Prompt to install PWA
  let deferredPrompt = null;
  const installBtn = document.getElementById('btn-install-pwa');

  // Set up install button click once
  installBtn.addEventListener('click', async () => {
    if (!deferredPrompt) return;
    installBtn.disabled = true;
    installBtn.textContent = '⏳ Installing...';
    try {
      deferredPrompt.prompt();
      const { outcome } = await deferredPrompt.userChoice;
      if (outcome === 'accepted') {
        showToast('📲 Installing app...');
      } else {
        installBtn.disabled = false;
        installBtn.textContent = '📲 Install App';
      }
    } catch (e) {
      installBtn.disabled = false;
      installBtn.textContent = '📲 Install App';
    }
    deferredPrompt = null;
  });

  window.addEventListener('beforeinstallprompt', (e) => {
    e.preventDefault();
    deferredPrompt = e;
    installBtn.disabled = false;
    installBtn.textContent = '📲 Install App';
  });

  window.addEventListener('appinstalled', () => {
    deferredPrompt = null;
    installBtn.textContent = '✅ Installed';
    installBtn.classList.add('installed');
    installBtn.disabled = true;
    showToast('✅ App installed!');
  });

  // Check if already installed
  if (window.matchMedia('(display-mode: standalone)').matches || window.navigator.standalone) {
    installBtn.textContent = '✅ Installed';
    installBtn.classList.add('installed');
    installBtn.disabled = true;
  }
})();

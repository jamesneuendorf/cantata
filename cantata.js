/* Cantata — Core Hymnal & Audio Engine */
(function () {
'use strict';
var PIANO_MULTI_BASE = 'https://tambien.github.io/Piano/audio/';
var SALAMANDER_BASE = 'https://tonejs.github.io/audio/salamander/';
var SALAMANDER_SAMPLES = [
[60, 'C4'],  [63, 'Ds4'], [66, 'Fs4'], [69, 'A4'],
[48, 'C3'],  [51, 'Ds3'], [54, 'Fs3'], [57, 'A3'],
[72, 'C5'],  [45, 'A2'],  [42, 'Fs2'], [75, 'Ds5'],
[36, 'C2'],  [39, 'Ds2'],
[78, 'Fs5'], [81, 'A5'],  [84, 'C6']
];
var STEP_SEMITONE = { C: 0, D: 2, E: 4, F: 5, G: 7, A: 9, B: 11 };
var SHARP_SPELLING = [
['C', 0], ['C', 1], ['D', 0], ['D', 1], ['E', 0], ['F', 0],
['F', 1], ['G', 0], ['G', 1], ['A', 0], ['A', 1], ['B', 0]
];
var FLAT_SPELLING = [
['C', 0], ['D', -1], ['D', 0], ['E', -1], ['E', 0], ['F', 0],
['G', -1], ['G', 0], ['A', -1], ['A', 0], ['B', -1], ['B', 0]
];
var SHARP_NAMES = ['C', 'C#', 'D', 'D#', 'E', 'F', 'F#', 'G', 'G#', 'A', 'A#', 'B'];
var FLAT_NAMES = ['C', 'Db', 'D', 'Eb', 'E', 'F', 'Gb', 'G', 'Ab', 'A', 'Bb', 'B'];
var CHORD_INTERVALS = {
major: [0, 4, 7], '': [0, 4, 7],
minor: [0, 3, 7], m: [0, 3, 7],
dominant: [0, 4, 7, 10], '7': [0, 4, 7, 10],
'minor-seventh': [0, 3, 7, 10], m7: [0, 3, 7, 10],
'suspended-fourth': [0, 5, 7], sus4: [0, 5, 7],
diminished: [0, 3, 6], dim: [0, 3, 6],
'major-seventh': [0, 4, 7, 11], maj7: [0, 4, 7, 11],
'6': [0, 4, 7, 9], m6: [0, 3, 7, 9],
'9': [0, 4, 7, 10, 14], m9: [0, 3, 7, 10, 14], maj9: [0, 4, 7, 11, 14],
'7sus4': [0, 5, 7, 10], sus2: [0, 2, 7], add9: [0, 4, 7, 14],
dim7: [0, 3, 6, 9], aug: [0, 4, 8], m7b5: [0, 3, 6, 10], '5': [0, 7]
};
var TYPE_TO_DIV = {
'16th': 3, eighth3: 4, eighth: 6, 'eighth.': 9,
quarter3: 8, quarter: 12, 'quarter.': 18,
half3: 16, half: 24, 'half.': 36,
whole: 48, 'whole.': 72, breve: 96
};
var KEY_SHARPS = ['F', 'C', 'G', 'D', 'A', 'E', 'B'];
var KEY_FLATS = ['B', 'E', 'A', 'D', 'G', 'C', 'F'];
var KIND_MAP = {
'': 'major', m: 'minor', '7': 'dominant', m7: 'minor-seventh',
maj7: 'major-seventh', maj9: 'major-ninth', '9': 'dominant-ninth', m9: 'minor-ninth',
'6': 'major-sixth', m6: 'minor-sixth', sus4: 'suspended-fourth', '7sus4': 'suspended-fourth',
sus2: 'suspended-second', add9: 'major', dim: 'diminished', dim7: 'diminished-seventh',
aug: 'augmented', m7b5: 'half-diminished', '5': 'power'
};
var DIATONIC_SCALE_PCS = [0, 2, 4, 5, 7, 9, 11];
var audioCtx = null;
var masterOutGain = null;
var audioUnlockedOnce = false;
var dryGain = null;
var wetGain = null;
var reverbNode = null;
var reverbHpFilter = null;
var sympFilter = null;
var sympGain = null;
var compressor = null;
var limiter = null;
var sampleProgressListeners = new Set();
var exprFilter = null;
var mudTrimFilter = null;
var warmBodyFilter = null;
var presenceShelf = null;
var exprGain = null;
var melodyBus = null;
var accompBus = null;
var noiseBuffer = null;
var damperNoiseBuffer = null;
var liveAftertouch = 0.38;
var sampleLoadState = 'idle';
var decodePromise = null;
var rawSampleBytes = new Map();
var rawFetchInflight = new Map();
var pianoSoftBuffers = new Map();
var pianoMedBuffers = new Map();
var pianoLoudBuffers = new Map();
var lastPedalCycleTime = -1;
var activeVoices = new Set();
var sustainPedalDown = false;
var midiCC64Value = 0;
var midiEventLog = [];
var engineSettings = {
timbre: 'piano',      
melodyLevel: 1.0,     
accompLevel: 1.0,     
melodyFade: false,    
stanzaIdx: 0,
echoMute: false       
};
var lastRawCtxTime = -1;
var lastRawPerfMs = 0;
function escXml(s) {
return String(s).replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;').replace(/"/g, '&quot;');
}
function midiToFreq(midi) {
return 440 * Math.pow(2, (midi - 69) / 12);
}
function midiToNoteLabel(midi) {
if (!Number.isFinite(midi)) return '';
var idx = ((Math.round(midi) % 12) + 12) % 12;
var oct = Math.floor(Math.round(midi) / 12) - 1;
var names = ['Do', 'Do#', 'Re', 'Mib', 'Mi', 'Fa', 'Fa#', 'Sol', 'Sol#', 'La', 'Sib', 'Si'];
return names[idx] + oct;
}
function keyNameFromFifths(fifths) {
var majNames = {
'-7': 'Dob', '-6': 'Solb', '-5': 'Reb', '-4': 'Lab', '-3': 'Mib', '-2': 'Sib', '-1': 'Fa',
'0': 'Do', '1': 'Sol', '2': 'Re', '3': 'La', '4': 'Mi', '5': 'Si', '6': 'Fa#', '7': 'Do#'
};
return majNames[String(fifths)] || 'Do';
}
function transposeFifths(baseFifths, semitones) {
var s = Math.round(Number(semitones) || 0);
if (!s) return baseFifths || 0;
var tonicPc = ((((baseFifths || 0) * 7) % 12) + 12) % 12;
var newPc = ((tonicPc + s) % 12 + 12) % 12;
var pcToFifths = [0, -5, 2, -3, 4, -1, 6, 1, -4, 3, -2, 5];
var cand = pcToFifths[newPc];
if (cand === 6 && (baseFifths < 0 || s < 0)) cand = -6;
return cand;
}
function spellMidiForKey(midi, fifths) {
var m = Math.round(midi);
var pc = ((m % 12) + 12) % 12;
var table = (fifths < 0) ? FLAT_SPELLING : SHARP_SPELLING;
var pair = table[pc];
var step = pair[0];
var alter = pair[1];
var octave = Math.floor((m - STEP_SEMITONE[step] - alter) / 12) - 1;
return { step: step, alter: alter, octave: octave, midi: m };
}
function transposeChordSym(sym, semitones, preferFlats) {
if (!sym || !semitones) return sym;
var parts = String(sym).split('/', 2);
var main = parts[0];
var bass = parts.length > 1 ? parts[1] : null;
var names = preferFlats ? FLAT_NAMES : SHARP_NAMES;
function shiftRoot(rStr) {
if (!rStr) return rStr;
var st = rStr[0].toUpperCase();
if (STEP_SEMITONE[st] === undefined) return rStr;
var rest = rStr.slice(1);
var alt = 0;
if (rest.startsWith('#')) { alt = 1; rest = rest.slice(1); }
else if (rest.startsWith('b')) { alt = -1; rest = rest.slice(1); }
var pc = ((STEP_SEMITONE[st] + alt + semitones) % 12 + 12) % 12;
return names[pc] + rest;
}
var out = shiftRoot(main);
if (bass) {
out += '/' + shiftRoot(bass);
}
return out;
}
function computeEffectiveMelodyMult() {
if (engineSettings.echoMute) return 0.0;
var fadeMult = 1.0;
if (engineSettings.melodyFade) {
if (engineSettings.stanzaIdx === 1) fadeMult = 0.42;
else if (engineSettings.stanzaIdx >= 2) fadeMult = 0.0;
}
return Math.max(0, Math.min(1, engineSettings.melodyLevel * fadeMult));
}
function syncMixBuses(immediate) {
if (!audioCtx || !melodyBus || !accompBus) return;
var now = audioCtx.currentTime;
var melT = Math.max(0.0001, computeEffectiveMelodyMult());
var accT = engineSettings.echoMute ? 0.0001 : Math.max(0.0001, engineSettings.accompLevel);
if (immediate) {
melodyBus.gain.setValueAtTime(melT, now);
accompBus.gain.setValueAtTime(accT, now);
} else {
melodyBus.gain.setTargetAtTime(melT, now, 0.045);
accompBus.gain.setTargetAtTime(accT, now, 0.045);
}
}
function setEngineSettings(patch) {
if (!patch) return;
if (patch.timbre !== undefined) engineSettings.timbre = 'piano';
if (patch.melodyLevel !== undefined) engineSettings.melodyLevel = Math.max(0, Math.min(1, Number(patch.melodyLevel)));
if (patch.accompLevel !== undefined) engineSettings.accompLevel = Math.max(0, Math.min(1, Number(patch.accompLevel)));
if (patch.melodyFade !== undefined) engineSettings.melodyFade = Boolean(patch.melodyFade);
if (patch.stanzaIdx !== undefined) engineSettings.stanzaIdx = Math.max(0, Number(patch.stanzaIdx) || 0);
if (patch.echoMute !== undefined) engineSettings.echoMute = Boolean(patch.echoMute);
syncMixBuses(false);
}
function getEngineSettings() {
return {
timbre: engineSettings.timbre,
melodyLevel: engineSettings.melodyLevel,
accompLevel: engineSettings.accompLevel,
melodyFade: engineSettings.melodyFade,
stanzaIdx: engineSettings.stanzaIdx,
echoMute: engineSettings.echoMute,
effectiveMelodyMult: computeEffectiveMelodyMult()
};
}
function recordMidiEvent(evt) {
midiEventLog.push(evt);
if (midiEventLog.length > 400) midiEventLog.shift();
}
function sendMidiCC64(value, atTime) {
var clamped = Math.max(0, Math.min(127, Math.round(Number(value) || 0)));
var now = audioCtx ? audioCtx.currentTime : 0;
var t = Math.max(now, Number.isFinite(atTime) ? atTime : now);
var isDown = clamped >= 64;
recordMidiEvent({
time: t, status: 0xB0, channel: 0, cc: 64, value: clamped,
label: isDown ? 'CC64_DOWN' : 'CC64_UP'
});
midiCC64Value = clamped;
sustainPedalDown = isDown;
if (audioCtx) {
if (!isDown) {
Array.from(activeVoices).forEach(function (v) {
if (typeof v.dampAt === 'function' && v.startTime < t - 0.002 && v.keyReleaseTime <= t + 0.004) {
v.dampAt(t, 0.060);
}
});
if (wetGain) {
var baseWet = 0.19 + liveAftertouch * 0.08;
try { wetGain.gain.setTargetAtTime(baseWet, t, 0.035); } catch (_) {}
}
} else if (wetGain) {
var pedalWet = Math.min(0.32, 0.19 + liveAftertouch * 0.08 + 0.025);
try { wetGain.gain.setTargetAtTime(pedalWet, t, 0.045); } catch (_) {}
}
}
}
function getVisualAudioTime(ctx) {
if (!ctx) return 0;
if (ctx.state && ctx.state !== 'running') return ctx.currentTime || 0;
var pNow = (typeof performance !== 'undefined' && performance.now) ? performance.now() : Date.now();
var rawCtx = ctx.currentTime;
if (rawCtx !== lastRawCtxTime || lastRawPerfMs === 0) {
lastRawCtxTime = rawCtx;
lastRawPerfMs = pNow;
}
var smoothCtx = rawCtx + Math.max(0, Math.min(0.05, (pNow - lastRawPerfMs) / 1000));
var frameLead = 0.016;
if (typeof ctx.getOutputTimestamp === 'function') {
try {
var ts = ctx.getOutputTimestamp();
if (ts && ts.contextTime > 0 && ts.performanceTime > 0) {
var interp = ts.contextTime + (pNow - ts.performanceTime) / 1000;
if (isFinite(interp) && Math.abs(interp - rawCtx) < 0.35) {
return Math.max(0, interp + frameLead);
}
}
} catch (_) {}
}
var lat = (typeof ctx.outputLatency === 'number' && ctx.outputLatency > 0)
? ctx.outputLatency
: ((typeof ctx.baseLatency === 'number' && ctx.baseLatency > 0) ? ctx.baseLatency : 0.020);
var safeLat = Math.max(0, Math.min(0.25, lat));
return Math.max(0, smoothCtx - safeLat + frameLead);
}
function notifySampleState() {
var st = {
state: sampleLoadState,
loadedCount: pianoMedBuffers.size,
totalCount: SALAMANDER_SAMPLES.length
};
sampleProgressListeners.forEach(function (fn) {
try { fn(st); } catch (_) {}
});
}
function onSampleStateChange(fn) {
if (typeof fn === 'function') sampleProgressListeners.add(fn);
return function () { sampleProgressListeners.delete(fn); };
}
var IS_APPLE_TOUCH = (typeof navigator !== 'undefined') && (
/iPad|iPhone|iPod/i.test(navigator.userAgent || '') ||
(/Macintosh/i.test(navigator.userAgent || '') && Number(navigator.maxTouchPoints) > 1)
);
var IS_COMPACT_DEVICE = IS_APPLE_TOUCH || (typeof navigator !== 'undefined' && (
/Android/i.test(navigator.userAgent || '') ||
(Number(navigator.deviceMemory) > 0 && Number(navigator.deviceMemory) <= 4)
));
var iosSilentAudioEl = null;
var iosSilentAudioUrl = '';
var iosSilentAudioPlayedOnce = false;
var audioUnlockedWhileRunning = false;
var globalUnlockArmed = false;
var lastSampleFailMs = 0;
var GLOBAL_UNLOCK_EVENTS = ['touchstart', 'touchend', 'mousedown', 'mouseup', 'click', 'keydown'];
function buildSilentWavUrl() {
if (iosSilentAudioUrl) return iosSilentAudioUrl;
var numSamples = 800;
var totalLen = 44 + numSamples;
var buf = new Uint8Array(totalLen);
var writeStr = function (off, s) { for (var i = 0; i < s.length; i++) buf[off + i] = s.charCodeAt(i); };
var writeU32 = function (off, v) {
buf[off] = v & 255; buf[off + 1] = (v >> 8) & 255;
buf[off + 2] = (v >> 16) & 255; buf[off + 3] = (v >> 24) & 255;
};
var writeU16 = function (off, v) { buf[off] = v & 255; buf[off + 1] = (v >> 8) & 255; };
writeStr(0, 'RIFF');
writeU32(4, 36 + numSamples);
writeStr(8, 'WAVE');
writeStr(12, 'fmt ');
writeU32(16, 16);
writeU16(20, 1);
writeU16(22, 1);
writeU32(24, 8000);
writeU32(28, 8000);
writeU16(32, 1);
writeU16(34, 8);
writeStr(36, 'data');
writeU32(40, numSamples);
buf.fill(128, 44);
try {
if (typeof Blob !== 'undefined' && typeof URL !== 'undefined' && URL.createObjectURL) {
iosSilentAudioUrl = URL.createObjectURL(new Blob([buf], { type: 'audio/wav' }));
return iosSilentAudioUrl;
}
} catch (_) {}
var bin = '';
for (var j = 0; j < totalLen; j++) bin += String.fromCharCode(buf[j]);
iosSilentAudioUrl = 'data:audio/wav;base64,' + btoa(bin);
return iosSilentAudioUrl;
}
function syncAudioSessionCategory(forceMic) {
var micOn = forceMic != null ? Boolean(forceMic) : Boolean(window.__HM_COACH__ && window.__HM_COACH__.isMicActive && window.__HM_COACH__.isMicActive());
var targetType = micOn ? 'play-and-record' : 'playback';
var hasNativeSession = false;
try {
if (typeof navigator !== 'undefined' && navigator.audioSession) {
hasNativeSession = true;
if (navigator.audioSession.type !== targetType) {
navigator.audioSession.type = targetType;
}
}
} catch (_) {}
if (!IS_APPLE_TOUCH || typeof document === 'undefined' || micOn) return;
if (hasNativeSession && iosSilentAudioPlayedOnce) return;
try {
if (!iosSilentAudioEl) {
var el = document.createElement('audio');
el.setAttribute('playsinline', '');
el.setAttribute('webkit-playsinline', '');
el.setAttribute('x-webkit-airplay', 'deny');
el.preload = 'auto';
el.loop = !hasNativeSession;
el.volume = 0.01;
el.style.display = 'none';
el.src = buildSilentWavUrl();
if (document.body) document.body.appendChild(el);
iosSilentAudioEl = el;
} else if (!iosSilentAudioEl.parentNode && document.body) {
document.body.appendChild(iosSilentAudioEl);
}
if (iosSilentAudioEl && (iosSilentAudioEl.paused || !iosSilentAudioPlayedOnce)) {
var playP = iosSilentAudioEl.play();
if (playP && typeof playP.then === 'function') {
playP.then(function () { iosSilentAudioPlayedOnce = true; }).catch(function () {});
} else {
iosSilentAudioPlayedOnce = true;
}
}
} catch (_) {}
}
function onGlobalUserGesture() {
var ctx = unlockAudio();
if (ctx && ctx.state === 'running' && audioUnlockedWhileRunning) {
disarmGlobalGestureUnlock();
}
}
function armGlobalGestureUnlock() {
if (globalUnlockArmed || typeof window === 'undefined') return;
globalUnlockArmed = true;
for (var i = 0; i < GLOBAL_UNLOCK_EVENTS.length; i++) {
window.addEventListener(GLOBAL_UNLOCK_EVENTS[i], onGlobalUserGesture, { capture: true, passive: true });
}
}
function disarmGlobalGestureUnlock() {
if (!globalUnlockArmed || typeof window === 'undefined') return;
globalUnlockArmed = false;
for (var i = 0; i < GLOBAL_UNLOCK_EVENTS.length; i++) {
window.removeEventListener(GLOBAL_UNLOCK_EVENTS[i], onGlobalUserGesture, true);
}
}
if (typeof document !== 'undefined' && document.addEventListener) {
document.addEventListener('visibilitychange', function () {
if (document.hidden) {
if (iosSilentAudioEl && !iosSilentAudioEl.paused) {
try { iosSilentAudioEl.pause(); } catch (_) {}
}
} else {
iosSilentAudioPlayedOnce = false;
if (!audioCtx || audioCtx.state !== 'running') {
audioUnlockedWhileRunning = false;
armGlobalGestureUnlock();
}
}
});
}
if (typeof window !== 'undefined' && window.addEventListener) {
window.addEventListener('pageshow', function () {
iosSilentAudioPlayedOnce = false;
if (!audioCtx || audioCtx.state !== 'running') {
audioUnlockedWhileRunning = false;
armGlobalGestureUnlock();
}
});
}
armGlobalGestureUnlock();
function ensureAudioRunningAndSettled() {
var ctx = ensureAudioContext();
if (!ctx) return Promise.resolve(null);
if (ctx.state === 'running') {
audioUnlockedWhileRunning = true;
return Promise.resolve(ctx);
}
return new Promise(function (resolve) {
var done = false;
var finish = function () {
if (done) return;
done = true;
clearTimeout(timer);
if (ctx && ctx.removeEventListener) {
try { ctx.removeEventListener('statechange', onState); } catch (_) {}
}
if (ctx && ctx.state === 'running') audioUnlockedWhileRunning = true;
resolve(audioCtx || ctx);
};
var onState = function () {
if (ctx && ctx.state === 'running') finish();
};
var timer = setTimeout(finish, 320);
if (ctx.addEventListener) {
try { ctx.addEventListener('statechange', onState); } catch (_) {}
}
try {
var p = ctx.resume();
if (p && typeof p.then === 'function') {
p.then(finish, finish);
} else if (ctx.state === 'running') {
finish();
}
} catch (_) {
finish();
}
});
}
function buildSanctuaryImpulseResponse(ctx) {
var sr = ctx.sampleRate || 48000;
var durSec = 2.25;
var len = Math.floor(sr * durSec);
var ir = ctx.createBuffer(2, len, sr);
var s = 0x5A17C0DE >>> 0;
var rand = function () {
s = (s + 0x6D2B79F5) >>> 0;
var t = Math.imul(s ^ (s >>> 15), 1 | s);
t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
return (((t ^ (t >>> 14)) >>> 0) / 4294967296) * 2 - 1;
};
var erTaps = [
[0.011, 0.42, -0.55], [0.016, 0.38, 0.58], [0.022, 0.34, -0.40],
[0.027, 0.31, 0.48],  [0.033, 0.27, -0.68], [0.039, 0.25, 0.62],
[0.044, 0.22, -0.25], [0.049, 0.20, 0.34],  [0.054, 0.17, -0.52],
[0.059, 0.15, 0.46],  [0.064, 0.13, -0.30], [0.068, 0.11, 0.38]
];
var preDelay = Math.floor(sr * 0.022);
var decayLow = Math.exp(-6.91 / Math.max(1, sr * 2.15));
var decayHigh = Math.exp(-6.91 / Math.max(1, sr * 1.05));
for (var ch = 0; ch < 2; ch++) {
var data = ir.getChannelData(ch);
for (var ti = 0; ti < erTaps.length; ti++) {
var tap = erTaps[ti];
var idx = Math.floor(sr * (tap[0] + (ch === 1 ? 0.0014 : 0)));
if (idx >= 0 && idx < len - 3) {
var panGain = ch === 0 ? (0.5 - tap[2] * 0.42) : (0.5 + tap[2] * 0.42);
var amp = tap[1] * panGain * 0.46;
data[idx] += amp;
data[idx + 1] += amp * 0.48;
data[idx + 2] += amp * 0.18;
}
}
var lpLow = 0, lpHigh = 0;
var envLow = 1.0, envHigh = 1.0;
for (var i = preDelay; i < len; i++) {
envLow *= decayLow;
envHigh *= decayHigh;
var tTail = (i - preDelay) / sr;
var fadeIn = 1.0 - Math.exp(-tTail / 0.042);
var n = rand();
lpLow = lpLow * 0.84 + n * 0.16;
lpHigh = lpHigh * 0.42 + n * 0.58;
data[i] += fadeIn * (lpLow * envLow * 0.44 + (lpHigh - lpLow) * envHigh * 0.22);
}
}
return ir;
}
function playDamperFeltNoise(atTime) {
if (!audioCtx || !damperNoiseBuffer || !exprFilter) return;
try {
var now = audioCtx.currentTime;
var t0 = Math.max(now + 0.002, atTime);
var src = audioCtx.createBufferSource();
src.buffer = damperNoiseBuffer;
var lp = audioCtx.createBiquadFilter();
lp.type = 'bandpass';
lp.frequency.setValueAtTime(340, t0);
lp.Q.value = 1.1;
var g = audioCtx.createGain();
g.gain.setValueAtTime(0.0001, t0);
g.gain.linearRampToValueAtTime(0.014, t0 + 0.008);
g.gain.exponentialRampToValueAtTime(0.0001, t0 + 0.042);
src.connect(lp);
lp.connect(g);
g.connect(exprFilter);
src.start(t0);
src.stop(t0 + 0.050);
} catch (_) {}
}
function cycleSustainPedal(chordTime) {
if (!audioCtx) return;
var now = audioCtx.currentTime;
var effChord = Math.max(now + 0.004, chordTime);
if (Math.abs(effChord - lastPedalCycleTime) < 0.035) return;
lastPedalCycleTime = effChord;
var clearAt = effChord + 0.036;
var dampedAny = false;
Array.from(activeVoices).forEach(function (v) {
if (v.voice !== 'soprano' && v.startTime < effChord - 0.025 && typeof v.dampAt === 'function') {
v.dampAt(clearAt, v.midi < 55 ? 0.145 : 0.110);
dampedAny = true;
}
});
if (dampedAny) playDamperFeltNoise(clearAt);
if (sympGain) {
try {
sympGain.gain.setTargetAtTime(0.022 + liveAftertouch * 0.020, clearAt, 0.035);
sympGain.gain.setTargetAtTime(0.038 + liveAftertouch * 0.028, clearAt + 0.045, 0.085);
} catch (_) {}
}
}
function ensureAudioContext() {
var AC = window.AudioContext || window.webkitAudioContext;
if (!AC) return null;
if (!audioCtx) {
try {
audioCtx = new AC({ latencyHint: 'interactive' });
} catch (_) {
audioCtx = new AC();
}
masterOutGain = audioCtx.createGain();
masterOutGain.gain.value = 1.0;
try { masterOutGain.gain.setValueAtTime(1.0, audioCtx.currentTime); } catch (_) {}
masterOutGain.connect(audioCtx.destination);
var onCtxStateChange = function () {
if (!audioCtx) return;
if (audioCtx.state === 'running') {
audioUnlockedWhileRunning = true;
disarmGlobalGestureUnlock();
} else {
audioUnlockedWhileRunning = false;
armGlobalGestureUnlock();
}
};
if (audioCtx.addEventListener) {
try { audioCtx.addEventListener('statechange', onCtxStateChange); } catch (_) {}
} else {
audioCtx.onstatechange = onCtxStateChange;
}
compressor = audioCtx.createDynamicsCompressor();
compressor.threshold.value = -8;
compressor.knee.value = 18;
compressor.ratio.value = 1.75;
compressor.attack.value = 0.028;
compressor.release.value = 0.24;
limiter = audioCtx.createDynamicsCompressor();
limiter.threshold.value = -1.5;
limiter.knee.value = 3;
limiter.ratio.value = 12;
limiter.attack.value = 0.002;
limiter.release.value = 0.08;
compressor.connect(limiter);
limiter.connect(masterOutGain);
dryGain = audioCtx.createGain();
dryGain.gain.value = 0.84;
dryGain.connect(compressor);
wetGain = audioCtx.createGain();
wetGain.gain.value = 0.22;
wetGain.connect(compressor);
exprGain = audioCtx.createGain();
exprGain.gain.value = 0.95;
mudTrimFilter = audioCtx.createBiquadFilter();
mudTrimFilter.type = 'peaking';
mudTrimFilter.frequency.value = 280;
mudTrimFilter.Q.value = 1.05;
mudTrimFilter.gain.value = -1.6;
warmBodyFilter = audioCtx.createBiquadFilter();
warmBodyFilter.type = 'lowshelf';
warmBodyFilter.frequency.value = 135;
warmBodyFilter.gain.value = 1.2;
presenceShelf = audioCtx.createBiquadFilter();
presenceShelf.type = 'highshelf';
presenceShelf.frequency.value = 3600;
presenceShelf.gain.value = 1.35;
exprFilter = audioCtx.createBiquadFilter();
exprFilter.type = 'lowpass';
exprFilter.frequency.value = 11500;
exprFilter.Q.value = 0.55;
exprGain.connect(mudTrimFilter);
mudTrimFilter.connect(warmBodyFilter);
warmBodyFilter.connect(presenceShelf);
presenceShelf.connect(exprFilter);
exprFilter.connect(dryGain);
melodyBus = audioCtx.createGain();
accompBus = audioCtx.createGain();
melodyBus.connect(exprGain);
accompBus.connect(exprGain);
syncMixBuses(true);
try {
reverbHpFilter = audioCtx.createBiquadFilter();
reverbHpFilter.type = 'highpass';
reverbHpFilter.frequency.value = 185;
reverbHpFilter.Q.value = 0.65;
reverbNode = audioCtx.createConvolver();
reverbNode.buffer = buildSanctuaryImpulseResponse(audioCtx);
reverbHpFilter.connect(reverbNode);
reverbNode.connect(wetGain);
wetGain._convolver = reverbNode;
exprFilter.connect(reverbHpFilter);
sympFilter = audioCtx.createBiquadFilter();
sympFilter.type = 'bandpass';
sympFilter.frequency.value = 620;
sympFilter.Q.value = 0.72;
sympGain = audioCtx.createGain();
sympGain.gain.value = 0.032;
exprFilter.connect(sympFilter);
sympFilter.connect(sympGain);
sympGain.connect(reverbNode);
} catch (_) {
exprFilter.connect(wetGain);
}
try {
var srN = audioCtx.sampleRate;
var nLen = Math.floor(srN * 0.025);
noiseBuffer = audioCtx.createBuffer(1, nLen, srN);
var d = noiseBuffer.getChannelData(0);
for (var j = 0; j < nLen; j++) d[j] = (Math.random() * 2 - 1) * (1 - j / nLen);
var dLen = Math.floor(srN * 0.048);
damperNoiseBuffer = audioCtx.createBuffer(1, dLen, srN);
var dd = damperNoiseBuffer.getChannelData(0);
var dlp = 0;
for (var dj = 0; dj < dLen; dj++) {
var dEnv = Math.sin(Math.PI * (dj / dLen));
dlp = dlp * 0.88 + (Math.random() * 2 - 1) * 0.12;
dd[dj] = dlp * dEnv;
}
} catch (_) {}
}
return audioCtx;
}
function applyLiveAftertouch(val) {
var clamped = Math.max(0, Math.min(1, Number(val) || 0));
liveAftertouch = clamped;
if (audioCtx && exprFilter && warmBodyFilter && exprGain && wetGain) {
var now = audioCtx.currentTime;
exprFilter.frequency.setTargetAtTime(7200 + clamped * 6300, now, 0.045);
warmBodyFilter.gain.setTargetAtTime(0.9 + clamped * 1.3, now, 0.045);
if (presenceShelf) presenceShelf.gain.setTargetAtTime(0.9 + clamped * 1.2, now, 0.045);
exprGain.gain.setTargetAtTime(0.90 + clamped * 0.16, now, 0.045);
wetGain.gain.setTargetAtTime(0.19 + clamped * 0.08, now, 0.055);
if (sympGain) sympGain.gain.setTargetAtTime(0.026 + clamped * 0.030, now, 0.060);
activeVoices.forEach(function (v) {
if (typeof v.onAftertouch === 'function') v.onAftertouch(clamped, now);
});
}
}
function unlockAudio() {
syncAudioSessionCategory();
var ctx = ensureAudioContext();
if (!ctx) return null;
if (masterOutGain && masterOutGain.gain.value < 0.99) {
try {
masterOutGain.gain.cancelScheduledValues(ctx.currentTime);
masterOutGain.gain.setValueAtTime(1.0, ctx.currentTime);
} catch (_) {
masterOutGain.gain.value = 1.0;
}
}
if (ctx.state !== 'running') {
try {
var resP = ctx.resume();
if (resP && typeof resP.catch === 'function') resP.catch(function () {});
} catch (_) {}
}
if (!audioUnlockedOnce || ctx.state !== 'running' || !audioUnlockedWhileRunning) {
audioUnlockedOnce = true;
try {
var b = ctx.createBuffer(1, 1, ctx.sampleRate || 48000);
var s = ctx.createBufferSource();
var g = ctx.createGain();
g.gain.value = 0;
s.buffer = b;
s.connect(g);
g.connect(ctx.destination);
if (typeof s.start === 'function') s.start(0);
else if (typeof s.noteOn === 'function') s.noteOn(0);
if (ctx.state === 'running') audioUnlockedWhileRunning = true;
} catch (_) {}
}
if (ctx.state === 'running' && audioUnlockedWhileRunning) {
disarmGlobalGestureUnlock();
} else {
armGlobalGestureUnlock();
}
var canRetryOffline = sampleLoadState === 'offline' && (Date.now() - lastSampleFailMs > 4000) && (typeof navigator === 'undefined' || navigator.onLine !== false);
if (sampleLoadState === 'idle' || canRetryOffline) {
if (canRetryOffline) sampleLoadState = 'idle';
warmupSamples();
}
return ctx;
}
function getBusForVoice(voice, ignoreMix) {
if (ignoreMix || !melodyBus || !accompBus) return exprGain || dryGain;
return voice === 'soprano' ? melodyBus : accompBus;
}
function connectWithPan(node, midi, width, voice, ignoreMix) {
if (!audioCtx) return node;
var dest = getBusForVoice(voice, ignoreMix);
var w = width != null ? width : 0.24;
if (w > 0 && typeof audioCtx.createStereoPanner === 'function') {
try {
var p = audioCtx.createStereoPanner();
p.pan.value = Math.max(-w, Math.min(w, ((midi - 60) / 24) * w));
node.connect(p);
p.connect(dest);
return p;
} catch (_) {}
}
node.connect(dest);
return node;
}
function fetchUrlBytes(cacheKey, url, fallbackUrl) {
if (rawSampleBytes.has(cacheKey)) return Promise.resolve(rawSampleBytes.get(cacheKey));
if (rawFetchInflight.has(cacheKey)) return rawFetchInflight.get(cacheKey);
var tryFetch = function (u) {
return fetch(u).then(function (r) { return (r && r.ok ? r.arrayBuffer() : null); }).catch(function () { return null; });
};
var p = tryFetch(url).then(function (arr) {
if (arr) { rawSampleBytes.set(cacheKey, arr); return arr; }
if (fallbackUrl) {
return tryFetch(fallbackUrl).then(function (fb) {
if (fb) rawSampleBytes.set(cacheKey, fb);
return fb || null;
});
}
return null;
}).finally(function () {
rawFetchInflight.delete(cacheKey);
});
rawFetchInflight.set(cacheKey, p);
return p;
}
var prefetchStarted = false;
function prefetchSampleBytes(fullSet) {
var stage1Count = IS_COMPACT_DEVICE ? 9 : 12;
var list = fullSet ? SALAMANDER_SAMPLES : SALAMANDER_SAMPLES.slice(0, stage1Count);
var tasks = [];
list.forEach(function (pair) {
var midi = pair[0], note = pair[1];
if (!pianoMedBuffers.has(midi)) {
tasks.push(fetchUrlBytes('med:' + midi, PIANO_MULTI_BASE + note + 'v10.mp3', SALAMANDER_BASE + note + '.mp3'));
}
if (!pianoSoftBuffers.has(midi)) {
tasks.push(fetchUrlBytes('soft:' + midi, PIANO_MULTI_BASE + note + 'v4.mp3', null));
}
if (!IS_COMPACT_DEVICE && fullSet && !pianoLoudBuffers.has(midi)) {
tasks.push(fetchUrlBytes('loud:' + midi, PIANO_MULTI_BASE + note + 'v12.mp3', null));
}
});
if (!prefetchStarted && !fullSet) {
prefetchStarted = true;
Promise.all(tasks).then(function () {
var idleFn = window.requestIdleCallback || function (cb) { setTimeout(cb, 350); };
idleFn(function () { prefetchSampleBytes(true); });
}).catch(function () {});
}
return Promise.all(tasks);
}
function trimAudioBuffer(ctx, decoded, maxDurSec) {
if (!decoded || !ctx || !(decoded.duration > maxDurSec + 0.25)) return decoded;
try {
var sr = decoded.sampleRate || ctx.sampleRate || 48000;
var keepFrames = Math.min(decoded.length, Math.floor(sr * maxDurSec));
if (keepFrames <= 0 || keepFrames >= decoded.length) return decoded;
var chs = decoded.numberOfChannels || 1;
var out = ctx.createBuffer(chs, keepFrames, sr);
var fadeLen = Math.min(keepFrames, Math.floor(sr * 0.05));
var fadeStart = keepFrames - fadeLen;
for (var c = 0; c < chs; c++) {
var srcData = decoded.getChannelData(c);
var dstData = out.getChannelData(c);
dstData.set(srcData.subarray(0, keepFrames));
for (var i = 0; i < fadeLen; i++) {
dstData[fadeStart + i] *= (1 - i / fadeLen);
}
}
return out;
} catch (_) {
return decoded;
}
}
function decodeAudioBufferSafe(ctx, arr) {
if (!ctx || !arr) return Promise.resolve(null);
return new Promise(function (resolve) {
var settled = false;
var done = function (buf) {
if (settled) return;
settled = true;
resolve(buf ? trimAudioBuffer(ctx, buf, 8.5) : null);
};
try {
var ret = ctx.decodeAudioData(arr, function (decoded) { done(decoded); }, function () { done(null); });
if (ret && typeof ret.then === 'function') {
ret.then(function (decoded) { done(decoded); }, function () { done(null); });
}
} catch (_) {
done(null);
}
});
}
function warmupSamples() {
if (sampleLoadState === 'ready') return Promise.resolve();
if (sampleLoadState === 'offline') {
if (Date.now() - lastSampleFailMs <= 4000 || (typeof navigator !== 'undefined' && navigator.onLine === false)) {
return Promise.resolve();
}
sampleLoadState = 'idle';
}
if (sampleLoadState === 'loading' && decodePromise) return decodePromise;
var ctx = ensureAudioContext();
if (!ctx) return Promise.resolve();
sampleLoadState = 'loading';
notifySampleState();
var okCount = 0;
var decodeItem = function (cacheKey, mapRef, midi, url, fb) {
if (mapRef.has(midi)) { rawSampleBytes.delete(cacheKey); okCount++; return Promise.resolve(); }
return fetchUrlBytes(cacheKey, url, fb).then(function (arr) {
if (!arr) return;
rawSampleBytes.delete(cacheKey);
return decodeAudioBufferSafe(ctx, arr).then(function (decoded) {
if (decoded) {
mapRef.set(midi, decoded);
okCount++;
notifySampleState();
}
});
}).catch(function () {});
};
var buildJobs = function (list, includeSoft, includeLoud) {
var jobs = [];
list.forEach(function (pair) {
var midi = pair[0], note = pair[1];
jobs.push(function () { return decodeItem('med:' + midi, pianoMedBuffers, midi, PIANO_MULTI_BASE + note + 'v10.mp3', SALAMANDER_BASE + note + '.mp3'); });
if (includeSoft) {
jobs.push(function () { return decodeItem('soft:' + midi, pianoSoftBuffers, midi, PIANO_MULTI_BASE + note + 'v4.mp3', null); });
}
if (includeLoud) {
jobs.push(function () { return decodeItem('loud:' + midi, pianoLoudBuffers, midi, PIANO_MULTI_BASE + note + 'v12.mp3', null); });
}
});
return jobs;
};
var runPaced = function (jobs, concurrency) {
var idx = 0;
var workers = [];
var n = Math.min(concurrency, jobs.length);
for (var w = 0; w < n; w++) {
workers.push((function next() {
if (idx >= jobs.length) return Promise.resolve();
var job = jobs[idx++];
return job().then(next, next);
})());
}
return Promise.all(workers);
};
var runIdleBackground = function (jobs) {
var idx = 0;
function step() {
if (idx >= jobs.length) { notifySampleState(); return; }
if (activeVoices.size > 0) {
setTimeout(step, 320);
return;
}
var job = jobs[idx++];
job().then(function () {
setTimeout(step, 90);
}, function () {
setTimeout(step, 90);
});
}
setTimeout(step, 300);
};
var stage1Count = IS_COMPACT_DEVICE ? 9 : 12;
var stage1List = SALAMANDER_SAMPLES.slice(0, stage1Count);
var stage2List = SALAMANDER_SAMPLES.slice(stage1Count);
decodePromise = runPaced(buildJobs(stage1List, true, false), 4).then(function () {
if (okCount > 0) {
sampleLoadState = 'ready';
} else {
sampleLoadState = 'offline';
lastSampleFailMs = Date.now();
}
notifySampleState();
if (okCount > 0) {
var bgJobs = [];
if (!IS_COMPACT_DEVICE) {
stage1List.forEach(function (pair) {
var midi = pair[0], note = pair[1];
bgJobs.push(function () { return decodeItem('loud:' + midi, pianoLoudBuffers, midi, PIANO_MULTI_BASE + note + 'v12.mp3', null); });
});
}
bgJobs = bgJobs.concat(buildJobs(stage2List, true, !IS_COMPACT_DEVICE));
runIdleBackground(bgJobs);
}
}).finally(function () {
decodePromise = null;
});
return decodePromise;
}
function ensurePianoReady(timeoutMs) {
var ctx = unlockAudio();
if (!ctx) return Promise.resolve(null);
var settleP = ensureAudioRunningAndSettled();
var needsSamples = sampleLoadState !== 'ready' && sampleLoadState !== 'offline';
if (!needsSamples) {
return settleP.then(function () { return ctx; });
}
var waitSamplesP = warmupSamples();
var reqWait = (Number.isFinite(timeoutMs) && timeoutMs > 0) ? timeoutMs : 1800;
var maxWait = Math.max(350, Math.min(3500, reqWait));
var raceP = new Promise(function (resolve) {
var done = false;
var timer = setTimeout(function () { if (!done) { done = true; resolve(); } }, maxWait);
waitSamplesP.then(function () {
if (!done) { done = true; clearTimeout(timer); resolve(); }
}).catch(function () {
if (!done) { done = true; clearTimeout(timer); resolve(); }
});
});
return Promise.all([settleP, raceP]).then(function () { return ctx; });
}
function findNearestFrom(mapRef, midi, readyFlag) {
var bestMidi = null, bestDist = Infinity;
mapRef.forEach(function (_, k) {
var dist = Math.abs(k - midi);
if (dist < bestDist) { bestDist = dist; bestMidi = k; }
});
if (bestMidi == null || (!readyFlag && bestDist > 5)) return null;
return { sampleMidi: bestMidi, dist: bestDist, buffer: mapRef.get(bestMidi) };
}
function computeEnvelopeGain(now, startTime, attackEnd, peak, sustainEnd, sustainLevel, stopAt) {
if (now <= startTime) return 0.0001;
if (now < attackEnd) return Math.max(0.0001, 0.0001 + (peak - 0.0001) * ((now - startTime) / Math.max(0.001, attackEnd - startTime)));
if (now < sustainEnd) return Math.max(0.0001, peak * Math.pow(sustainLevel / peak, (now - attackEnd) / Math.max(0.001, sustainEnd - attackEnd)));
if (now < stopAt) return Math.max(0.0001, sustainLevel * Math.pow(0.0001 / sustainLevel, (now - sustainEnd) / Math.max(0.001, stopAt - sustainEnd)));
return 0.0001;
}
function registerVoice(vObj, stopAt, primarySrc, outNode) {
activeVoices.add(vObj);
var cleaned = false;
var timer = null;
var cleanup = function () {
if (cleaned) return;
cleaned = true;
if (timer) { clearTimeout(timer); timer = null; }
activeVoices.delete(vObj);
if (outNode) { try { outNode.disconnect(); } catch (_) {} }
};
vObj._cleanup = cleanup;
if (primarySrc) {
try { primarySrc.onended = cleanup; } catch (_) {}
}
if (audioCtx) {
var ms = Math.max(80, Math.ceil((stopAt - audioCtx.currentTime) * 1000) + 220);
timer = setTimeout(cleanup, ms);
}
}
function playSampledPiano(midi, startTime, durSec, velocity, opts) {
if (!audioCtx) return false;
var isReady = sampleLoadState === 'ready';
var softHit = findNearestFrom(pianoSoftBuffers, midi, isReady);
var medHit = findNearestFrom(pianoMedBuffers, midi, isReady);
var loudHit = findNearestFrom(pianoLoudBuffers, midi, isReady);
if (!softHit && !medHit && !loudHit) return false;
startTime = Math.max(audioCtx.currentTime + 0.012, startTime);
var hand = opts.hand || 'rh';
var voice = opts.voice || (hand === 'rh' ? 'soprano' : 'bass');
var pedaled = Boolean(opts.pedaled);
var velNorm = Math.max(0, Math.min(1, (velocity - 0.30) / 0.64));
var hit = null;
var layerGain = 1.0;
if (velocity < 0.57 && softHit && softHit.dist <= 4) {
hit = softHit;
layerGain = 1.22;
} else if (velocity >= 0.85 && loudHit && loudHit.dist <= 4) {
hit = loudHit;
layerGain = 0.88;
} else if (medHit) {
hit = medHit;
layerGain = 1.0;
} else {
hit = softHit || loudHit;
layerGain = hit === softHit ? 1.22 : 0.88;
}
var g = audioCtx.createGain();
var noteFilter = audioCtx.createBiquadFilter();
noteFilter.type = 'lowpass';
var hammerCutoff = Math.min(11200, Math.max(3000, 2900 + velNorm * 7600 + (midi - 48) * 55));
noteFilter.frequency.setValueAtTime(hammerCutoff, startTime);
noteFilter.frequency.exponentialRampToValueAtTime(Math.max(2200, hammerCutoff * 0.72), startTime + Math.max(0.45, durSec));
var peak = Math.min(0.76, Math.max(0.05, Math.pow(velocity, 1.32) * 0.74 * layerGain));
var attackEnd = startTime + 0.006 + (1 - velNorm) * 0.007;
var keyReleaseTime = startTime + Math.max(0.10, durSec);
var sustainEnd = pedaled ? startTime + Math.max(durSec, midi < 55 ? 2.85 : 2.30) : (keyReleaseTime + 0.04);
var sustainLevel = Math.max(0.02, peak * 0.93);
var stopAt = sustainEnd + (pedaled ? (midi < 55 ? 1.55 : 1.25) : (midi < 52 ? 0.34 : 0.24));
g.gain.setValueAtTime(0.0001, startTime);
g.gain.linearRampToValueAtTime(peak, attackEnd);
g.gain.exponentialRampToValueAtTime(sustainLevel, sustainEnd);
g.gain.exponentialRampToValueAtTime(0.0001, stopAt);
noteFilter.connect(g);
var outNode = connectWithPan(g, midi, 0.36, voice, opts.ignoreMix);
var src = audioCtx.createBufferSource();
src.buffer = hit.buffer;
src.playbackRate.setValueAtTime(Math.pow(2, (midi - hit.sampleMidi) / 12), startTime);
src.connect(noteFilter);
src.start(startTime);
src.stop(stopAt + 0.05);
var sources = [src];
var vObj = {
midi: midi, hand: hand, voice: voice, startTime: startTime, keyReleaseTime: keyReleaseTime,
onAftertouch: function (atVal, now) {
try {
noteFilter.frequency.setTargetAtTime(Math.min(15500, hammerCutoff * (0.86 + atVal * 0.30)), now, 0.05);
} catch (_) {}
},
dampAt: function (dampTime, fadeSec) {
var fs = Math.max(0.022, Number(fadeSec) || 0.095);
try {
var now = audioCtx.currentTime;
var effT = Math.max(now, dampTime);
if (startTime > effT + 0.002) return;
var cur = Math.max(0.0001, computeEnvelopeGain(effT, startTime, attackEnd, peak, sustainEnd, sustainLevel, stopAt));
g.gain.cancelScheduledValues(effT);
g.gain.setValueAtTime(cur, effT);
g.gain.exponentialRampToValueAtTime(0.0001, effT + fs);
sources.forEach(function (s) { try { s.stop(effT + fs + 0.04); } catch (_) {} });
activeVoices.delete(vObj);
} catch (_) {}
},
release: function (fadeSec) {
var fs = Math.max(0.015, Number(fadeSec) || 0.14);
try {
var now = audioCtx.currentTime;
if (startTime > now + 0.004) {
g.gain.cancelScheduledValues(now);
g.gain.setValueAtTime(0.0001, now);
sources.forEach(function (s) { try { s.stop(now); } catch (_) {} });
if (vObj._cleanup) vObj._cleanup();
return;
}
var cur = Math.max(0.0001, computeEnvelopeGain(now, startTime, attackEnd, peak, sustainEnd, sustainLevel, stopAt));
g.gain.cancelScheduledValues(now);
g.gain.setValueAtTime(cur, now);
g.gain.exponentialRampToValueAtTime(0.0001, now + fs);
sources.forEach(function (s) { try { s.stop(now + fs + 0.04); } catch (_) {} });
} catch (_) {}
}
};
registerVoice(vObj, stopAt, sources[0], outNode);
return true;
}
function makeOscVoice(midi, startTime, durSec, velocity, opts, partials, config) {
if (!audioCtx) return;
var hand = opts.hand || 'rh';
var voice = opts.voice || (hand === 'rh' ? 'soprano' : 'bass');
var pedaled = Boolean(opts.pedaled);
var freq = midiToFreq(midi);
var vGain = audioCtx.createGain();
var filter = audioCtx.createBiquadFilter();
filter.type = 'lowpass';
var startCutoff = config.startCutoff(freq, velocity);
var endCutoff = config.endCutoff(freq, velocity);
filter.frequency.setValueAtTime(startCutoff, startTime);
if (endCutoff !== startCutoff) {
filter.frequency.exponentialRampToValueAtTime(Math.max(360, endCutoff), startTime + Math.max(0.28, durSec * 0.85));
}
filter.Q.value = config.q || 0.8;
var peak = Math.min(config.maxPeak || 0.62, Math.max(0.06, velocity * (config.velScale || 0.48)));
var attackEnd = startTime + (config.attackSec || 0.008);
var keyReleaseTime = startTime + Math.max(0.10, durSec);
var sustainEnd = config.sustained
? keyReleaseTime + (pedaled ? 0.35 : 0.02)
: (pedaled ? startTime + Math.max(durSec, midi < 55 ? 2.4 : 1.9) : keyReleaseTime);
var sustainLevel = Math.max(0.025, peak * (config.sustainRatio || 0.48));
var releaseTail = config.sustained ? (pedaled ? 0.55 : 0.14) : (pedaled ? (midi < 55 ? 1.25 : 0.98) : (midi < 52 ? 0.22 : 0.16));
var stopAt = sustainEnd + releaseTail;
vGain.gain.setValueAtTime(0.0001, startTime);
vGain.gain.linearRampToValueAtTime(peak, attackEnd);
if (config.sustained) {
vGain.gain.setValueAtTime(peak * (config.sustainRatio || 0.92), sustainEnd);
} else {
vGain.gain.exponentialRampToValueAtTime(sustainLevel, sustainEnd);
}
vGain.gain.exponentialRampToValueAtTime(0.0001, stopAt);
filter.connect(vGain);
var outNode = connectWithPan(vGain, midi, config.panWidth || 0.22, voice, opts.ignoreMix);
var oscs = [];
var lfo = null;
var lfoGain = null;
if (config.vibratoHz && durSec > 0.22) {
try {
lfo = audioCtx.createOscillator();
lfoGain = audioCtx.createGain();
lfo.frequency.setValueAtTime(config.vibratoHz, startTime);
lfoGain.gain.setValueAtTime(0, startTime);
lfoGain.gain.linearRampToValueAtTime(config.vibratoCents || 6.5, startTime + Math.min(0.35, durSec * 0.5));
lfo.connect(lfoGain);
lfo.start(startTime);
lfo.stop(stopAt + 0.05);
} catch (_) { lfo = null; lfoGain = null; }
}
partials.forEach(function (p) {
if (freq * p.mult > 11000) return;
var osc = audioCtx.createOscillator();
var og = audioCtx.createGain();
osc.type = p.type;
osc.frequency.setValueAtTime(freq * p.mult, startTime);
osc.detune.setValueAtTime(p.detune || 0, startTime);
og.gain.setValueAtTime(p.amp, startTime);
if (config.harmonicDecay && p.mult >= 2) {
og.gain.exponentialRampToValueAtTime(0.008, startTime + Math.max(0.18, durSec / p.mult));
}
if (lfoGain && p.mult === 1) lfoGain.connect(osc.detune);
osc.connect(og);
og.connect(filter);
osc.start(startTime);
osc.stop(stopAt + 0.05);
oscs.push(osc);
});
var vObj = {
midi: midi, hand: hand, voice: voice, startTime: startTime, keyReleaseTime: keyReleaseTime,
dampAt: function (dampTime, fadeSec) {
var fs = Math.max(0.015, Number(fadeSec) || 0.065);
try {
var now = audioCtx.currentTime;
var effT = Math.max(now, dampTime);
if (startTime > effT + 0.002) return;
var cur = Math.max(0.0001, computeEnvelopeGain(effT, startTime, attackEnd, peak, sustainEnd, sustainLevel, stopAt));
vGain.gain.cancelScheduledValues(effT);
vGain.gain.setValueAtTime(cur, effT);
vGain.gain.exponentialRampToValueAtTime(0.0001, effT + fs);
oscs.forEach(function (o) { try { o.stop(effT + fs + 0.04); } catch (_) {} });
if (lfo) try { lfo.stop(effT + fs + 0.04); } catch (_) {}
activeVoices.delete(vObj);
} catch (_) {}
},
release: function (fadeSec) {
var fs = Math.max(0.015, Number(fadeSec) || 0.12);
try {
var now = audioCtx.currentTime;
if (startTime > now + 0.004) {
vGain.gain.cancelScheduledValues(now);
vGain.gain.setValueAtTime(0.0001, now);
oscs.forEach(function (o) { try { o.stop(now); } catch (_) {} });
if (lfo) try { lfo.stop(now); } catch (_) {}
if (vObj._cleanup) vObj._cleanup();
return;
}
var cur = Math.max(0.0001, computeEnvelopeGain(now, startTime, attackEnd, peak, sustainEnd, sustainLevel, stopAt));
vGain.gain.cancelScheduledValues(now);
vGain.gain.setValueAtTime(cur, now);
vGain.gain.exponentialRampToValueAtTime(0.0001, now + fs);
oscs.forEach(function (o) { try { o.stop(now + fs + 0.04); } catch (_) {} });
if (lfo) try { lfo.stop(now + fs + 0.04); } catch (_) {}
} catch (_) {}
}
};
registerVoice(vObj, stopAt, oscs[0], outNode);
}
function playSynthPiano(midi, startTime, durSec, velocity, opts) {
makeOscVoice(midi, startTime, durSec, velocity, opts, [
{ mult: 1.0, detune: -1.1, type: 'sine', amp: 0.68 },
{ mult: 1.0, detune: 1.1, type: 'triangle', amp: 0.28 },
{ mult: 2.0, detune: 0.6, type: 'sine', amp: 0.19 },
{ mult: 3.0, detune: -0.8, type: 'sine', amp: 0.065 },
{ mult: 4.0, detune: 0.4, type: 'sine', amp: 0.024 }
], {
startCutoff: function (freq, vel) { return Math.min(4200, Math.max(1100, freq * (3.8 + vel * 2.8))); },
endCutoff: function (freq) { return Math.max(420, freq * 1.75); },
maxPeak: 0.56, velScale: 0.46, attackSec: 0.008, sustainRatio: 0.42, harmonicDecay: true, sustained: false
});
}
function schedulePianoVoice(midi, startTime, durationSec, velocity, opts) {
if (!audioCtx || !Number.isFinite(midi)) return;
var o = opts || {};
var clamped = Math.max(21, Math.min(108, Math.round(midi)));
var hand = o.hand || 'rh';
var voice = o.voice || (hand === 'rh' ? 'soprano' : 'bass');
Array.from(activeVoices).forEach(function (v) {
if (v.voice === voice && v.startTime < startTime - 0.002 && typeof v.dampAt === 'function') {
v.dampAt(startTime + 0.022, v.midi < 55 ? 0.115 : 0.090);
}
});
recordMidiEvent({
time: startTime, status: 0x90, channel: 0, midi: clamped,
velocity: Math.max(1, Math.min(127, Math.round(velocity * 127))),
hand: hand, voice: voice, label: 'NOTE_ON'
});
if (!playSampledPiano(clamped, startTime, durationSec, velocity, o)) {
playSynthPiano(clamped, startTime, durationSec, velocity, o);
}
}
function releasePianoNaturally() {
Array.from(activeVoices).forEach(function (v) { v.release(v.midi < 56 ? 0.55 : 0.42); });
activeVoices.clear();
sendMidiCC64(0, audioCtx ? audioCtx.currentTime : 0);
}
function dampPianoQuickly() {
Array.from(activeVoices).forEach(function (v) { v.release(0.12); });
activeVoices.clear();
sendMidiCC64(0, audioCtx ? audioCtx.currentTime : 0);
}
function auditionSingleNote(midi) {
ensurePianoReady(1800).then(function (ctx) {
if (!ctx) return;
schedulePianoVoice(midi, ctx.currentTime + 0.018, 0.85, 95 / 127, {
hand: 'rh', voice: 'soprano', pedaled: false, ignoreMix: true
});
});
}
function auditionChord(chordOrNotes) {
if (!chordOrNotes) return;
ensurePianoReady(1800).then(function (ctx) {
if (!ctx) return;
var t0 = ctx.currentTime + 0.020;
var voices = null;
if (!Array.isArray(chordOrNotes) && Number.isFinite(chordOrNotes.bassMidi) &&
Number.isFinite(chordOrNotes.tenorMidi) && Number.isFinite(chordOrNotes.altoMidi)) {
voices = [
{ voice: 'bass', midi: chordOrNotes.bassMidi },
{ voice: 'tenor', midi: chordOrNotes.tenorMidi },
{ voice: 'alto', midi: chordOrNotes.altoMidi }
];
if (Number.isFinite(chordOrNotes.sopranoMidi)) {
voices.push({ voice: 'soprano', midi: chordOrNotes.sopranoMidi });
}
} else {
var arr = (Array.isArray(chordOrNotes) ? chordOrNotes : (chordOrNotes.midiNotes || [])).slice().sort(function (a, b) { return a - b; });
if (!arr.length) return;
var names = arr.length >= 4 ? ['bass', 'tenor', 'alto', 'soprano'] : ['bass', 'tenor', 'alto'];
voices = arr.map(function (m, idx) { return { voice: names[Math.min(idx, names.length - 1)], midi: m }; });
}
triggerAccompEvent({
voices: voices, notes: voices.map(function (v) { return v.midi; }),
isChordChange: true, isFinalHarm: true,
harmIdx: chordOrNotes.harmIdx != null ? chordOrNotes.harmIdx : -1,
durPulses: 2.0, kind: 'chorale'
}, t0, 0.60, { ignoreMix: true });
});
}
function playBreathPulseTick(atTime, accent) {
if (!audioCtx || !noiseBuffer) return;
try {
var src = audioCtx.createBufferSource();
src.buffer = noiseBuffer;
var bp = audioCtx.createBiquadFilter();
bp.type = 'bandpass';
bp.frequency.setValueAtTime(accent ? 1350 : 980, atTime);
bp.Q.value = 3.2;
var g = audioCtx.createGain();
g.gain.setValueAtTime(0.0001, atTime);
g.gain.linearRampToValueAtTime(accent ? 0.14 : 0.09, atTime + 0.004);
g.gain.exponentialRampToValueAtTime(0.0001, atTime + 0.045);
src.connect(bp);
bp.connect(g);
g.connect(dryGain || masterOutGain || audioCtx.destination);
src.start(atTime);
src.stop(atTime + 0.055);
} catch (_) {}
}
function scheduleIntonationCadence(compiled, bpm, onTick, onDone) {
var ctx = unlockAudio();
if (!ctx || !compiled) {
if (onDone) onDone();
return function () {};
}
var cancelled = false;
var timers = [];
var secPerPulse = 60 / Math.max(40, bpm || 100);
var firstNote = compiled.notes && compiled.notes[0];
var sopMidi = firstNote ? firstNote.midi : 67;
var chordNotes = null;
if (compiled.harmonies && compiled.harmonies[0]) {
chordNotes = compiled.harmonies[0].voices.slice();
} else {
chordNotes = [sopMidi - 12, sopMidi - 5, sopMidi];
}
var t0 = ctx.currentTime + 0.025;
var vNames = ['bass', 'tenor', 'alto', 'soprano'];
chordNotes.forEach(function (m, idx) {
schedulePianoVoice(m, t0, secPerPulse * 1.45, idx === chordNotes.length - 1 ? 0.56 : 0.44, {
hand: idx >= chordNotes.length - 1 ? 'rh' : 'lh',
voice: vNames[Math.min(idx, 3)],
pedaled: true,
ignoreMix: true
});
});
playBreathPulseTick(t0, true);
if (onTick) onTick(1, 2);
timers.push(setTimeout(function () {
if (cancelled) return;
var t1 = ctx.currentTime + 0.01;
playBreathPulseTick(t1, false);
if (onTick) onTick(2, 2);
}, Math.round(secPerPulse * 1000)));
timers.push(setTimeout(function () {
if (cancelled) return;
if (onDone) onDone();
}, Math.round(secPerPulse * 2 * 1000)));
return function cancel() {
cancelled = true;
timers.forEach(clearTimeout);
};
}
function getDiatonicPitchClasses(fifths) {
var f = fifths || 0;
var tonicPc = ((f * 7) % 12 + 12) % 12;
return new Set(DIATONIC_SCALE_PCS.map(function (iv) { return (tonicPc + iv) % 12; }));
}
function parseChordSymbol(sym) {
if (!sym) return null;
var main = sym, bass = null;
if (sym.indexOf('/') !== -1) {
var sp = sym.split('/', 2);
main = sp[0];
bass = sp[1];
}
var rStep = main[0].toUpperCase();
var rest = main.slice(1), rAlt = 0;
if (rest.startsWith('#')) { rAlt = 1; rest = rest.slice(1); }
else if (rest.startsWith('b')) { rAlt = -1; rest = rest.slice(1); }
var rootPc = ((STEP_SEMITONE[rStep] + rAlt) % 12 + 12) % 12;
var bassPc = rootPc;
if (bass) {
var bStep = bass[0].toUpperCase();
var bAlt = bass.slice(1).startsWith('#') ? 1 : (bass.slice(1).startsWith('b') ? -1 : 0);
bassPc = ((STEP_SEMITONE[bStep] + bAlt) % 12 + 12) % 12;
}
return { sym: sym, rootStep: rStep, rootAlter: rAlt, rootPc: rootPc, suffix: rest, bass: bass, bassPc: bassPc };
}
function analyzeChoraleChord(parsed, opts) {
var o = opts || {};
var rootPc = parsed.rootPc, suffix = parsed.suffix, bassPc = parsed.bassPc;
var isCadentialDom = Boolean(o.isCadentialDom);
var canSuspend43 = Boolean(o.canSuspend43);
var isMinor = suffix === 'm' || suffix === 'm7' || suffix === 'm6' || suffix === 'm9' || suffix === 'minor' || suffix === 'minor-seventh';
var isDim = suffix === 'dim' || suffix === 'dim7' || suffix === 'm7b5' || suffix === 'diminished';
var isAug = suffix === 'aug' || suffix === 'augmented';
var thirdPc = (rootPc + (isMinor || isDim ? 3 : 4)) % 12;
var fifthPc = (rootPc + (isDim ? 6 : (isAug ? 8 : 7))) % 12;
var seventhPc = null;
var cadenceType = 'triad';
if (isCadentialDom && !isMinor && !isDim && !isAug) {
if (canSuspend43) {
cadenceType = 'sus4-3';
} else {
cadenceType = 'V7';
seventhPc = (rootPc + 10) % 12;
}
}
var allowedSet = new Set([rootPc, thirdPc, fifthPc]);
if (seventhPc !== null) allowedSet.add(seventhPc);
return {
sym: parsed.sym, rootStep: parsed.rootStep, rootAlter: parsed.rootAlter,
suffix: parsed.suffix, bass: parsed.bass, bassPc: bassPc,
isMinor: isMinor, isDim: isDim, isAug: isAug,
isFirstInversion: bassPc === thirdPc,
cadenceType: cadenceType,
rootPc: rootPc, thirdPc: thirdPc, fifthPc: fifthPc, seventhPc: seventhPc,
allowedPcs: Array.from(allowedSet)
};
}
function enumerateSATBCandidates(chordSpec, sopranoMidi) {
var rootPc = chordSpec.rootPc, thirdPc = chordSpec.thirdPc, fifthPc = chordSpec.fifthPc;
var seventhPc = chordSpec.seventhPc, bassPc = chordSpec.bassPc, allowedPcs = chordSpec.allowedPcs;
var isFirstInversion = chordSpec.isFirstInversion, cadenceType = chordSpec.cadenceType;
var s = Math.round(sopranoMidi);
var sPc = ((s % 12) + 12) % 12;
var innerMin = Math.max(43, s - 12);
var innerMax = s;
var innerPool = [];
for (var m = Math.max(45, innerMin); m <= innerMax; m++) {
var pc = ((m % 12) + 12) % 12;
if (allowedPcs.indexOf(pc) !== -1) innerPool.push(m);
}
if (innerPool.length < 2) {
for (var m2 = innerMin; m2 <= s; m2++) innerPool.push(m2);
}
var bassPool = [];
for (var b = 36; b <= 57; b++) {
if (((b % 12) + 12) % 12 === bassPc) bassPool.push(b);
}
var results = [];
for (var bi = 0; bi < bassPool.length; bi++) {
var bVal = bassPool[bi];
for (var ti = 0; ti < innerPool.length; ti++) {
var t = innerPool[ti];
if (t <= bVal + 2) continue;
var tPc = ((t % 12) + 12) % 12;
for (var ai = ti; ai < innerPool.length; ai++) {
var a = innerPool[ai];
if (a > s) continue;
var aPc = ((a % 12) + 12) % 12;
var pcs = [bassPc, tPc, aPc, sPc];
if (pcs.indexOf(rootPc) === -1 || pcs.indexOf(thirdPc) === -1) continue;
if (cadenceType === 'V7' && seventhPc !== null && pcs.indexOf(seventhPc) === -1) continue;
var rootCnt = 0, thirdCnt = 0, fifthCnt = 0, sevCnt = 0;
for (var k = 0; k < 4; k++) {
var p = pcs[k];
if (p === rootPc) rootCnt++;
else if (p === thirdPc) thirdCnt++;
else if (p === fifthPc) fifthCnt++;
else if (seventhPc !== null && p === seventhPc) sevCnt++;
}
if (sevCnt > 1) continue;
if (isFirstInversion && thirdCnt > 1) continue;
var staticScore = 0;
if (rootCnt === 2) staticScore -= 2.8;
else if (rootCnt === 1 && cadenceType !== 'V7') staticScore += 1.4;
if (fifthCnt >= 1) staticScore -= 2.4;
else staticScore += 1.6;
if (thirdCnt > 1) staticScore += 3.8;
if (t < a && a < s) staticScore -= 1.1;
else staticScore += 2.2;
if (a - t > 9) staticScore += 1.8;
if (t - bVal > 17) staticScore += (t - bVal - 17) * 0.45;
if (bVal < 40) staticScore += (40 - bVal) * 0.35;
if (bVal > 55) staticScore += (bVal - 55) * 0.6;
if (t < 48) staticScore += (48 - t) * 0.5;
if (a > 71) staticScore += (a - 71) * 0.6;
results.push({
voices: [bVal, t, a, s],
bassMidi: bVal, tenorMidi: t, altoMidi: a, sopranoMidi: s,
staticScore: staticScore
});
}
}
}
if (!results.length) {
for (var bIdx = 0; bIdx < bassPool.length; bIdx++) {
var bb = bassPool[bIdx];
for (var ti2 = 0; ti2 < innerPool.length; ti2++) {
var tt = innerPool[ti2];
if (tt <= bb) continue;
for (var ai2 = 0; ai2 < innerPool.length; ai2++) {
var aa = innerPool[ai2];
if (aa < tt || aa > s) continue;
var pcs2 = [bassPc, ((tt % 12) + 12) % 12, ((aa % 12) + 12) % 12, sPc];
if (pcs2.indexOf(rootPc) === -1 || pcs2.indexOf(thirdPc) === -1) continue;
results.push({ voices: [bb, tt, aa, s], bassMidi: bb, tenorMidi: tt, altoMidi: aa, sopranoMidi: s, staticScore: 8.0 });
}
}
}
}
if (!results.length) {
var bf = 36 + bassPc;
var af = Math.max(s - 12, Math.min(s - 3, bf + 12));
var tf = Math.max(s - 12, Math.min(af - 3, bf + 7));
results.push({ voices: [bf, tf, af, s], bassMidi: bf, tenorMidi: tf, altoMidi: af, sopranoMidi: s, staticScore: 20.0 });
}
return results;
}
function hasParallelFifthOrOctave(prevVoices, currVoices) {
if (!prevVoices || !currVoices || prevVoices.length < 4 || currVoices.length < 4) return false;
for (var i = 0; i < 4; i++) {
for (var j = i + 1; j < 4; j++) {
var d1 = currVoices[i] - prevVoices[i];
var d2 = currVoices[j] - prevVoices[j];
if (d1 === 0 || d2 === 0) continue;
if (d1 * d2 <= 0) continue;
var prevMod = Math.abs(prevVoices[j] - prevVoices[i]) % 12;
var currMod = Math.abs(currVoices[j] - currVoices[i]) % 12;
if ((prevMod === 0 && currMod === 0) || (prevMod === 7 && currMod === 7)) return true;
}
}
return false;
}
function satbTransitionCost(prevCand, currCand, prevSpec) {
var p = prevCand.voices;
var c = currCand.voices;
if (hasParallelFifthOrOctave(p, c)) return 100000;
var cost = 0;
if (c[1] > p[2] || c[2] < p[1] || c[0] >= p[1] || c[1] <= p[0]) cost += 18.0;
for (var v = 1; v <= 2; v++) {
var move = Math.abs(c[v] - p[v]);
if (move === 0) cost -= 2.4;
else if (move <= 2) cost += 0.35 * move;
else if (move <= 4) cost += 2.2 + (move - 2) * 0.9;
else cost += 5.5 + (move - 4) * 1.8;
}
var bMove = Math.abs(c[0] - p[0]);
if (bMove === 0) cost -= 0.8;
else if (bMove <= 2) cost += 0.25;
else if (bMove === 5 || bMove === 7 || bMove === 12) cost += 0.7;
else if (bMove <= 4) cost += 0.9;
else cost += 3.5 + (bMove - 5) * 0.8;
var dB = c[0] - p[0];
var dS = c[3] - p[3];
if (dB !== 0 && dS !== 0) {
if (dB * dS < 0) cost -= 2.6;
else {
cost += 1.6;
var outerMod = Math.abs(c[3] - c[0]) % 12;
if ((outerMod === 0 || outerMod === 7) && Math.abs(dS) > 2) cost += 9.5;
}
if (dB * dS < 0) {
var prevOuter = Math.abs(p[3] - p[0]) % 12;
var currOuter = Math.abs(c[3] - c[0]) % 12;
if ((prevOuter === 0 && currOuter === 0) || (prevOuter === 7 && currOuter === 7)) cost += 12.0;
}
}
if (prevSpec && prevSpec.cadenceType === 'V7' && prevSpec.seventhPc !== null) {
for (var vv = 1; vv <= 2; vv++) {
var pPc = ((p[vv] % 12) + 12) % 12;
if (pPc === prevSpec.seventhPc) {
var diff = c[vv] - p[vv];
if (diff === -1 || diff === -2) cost -= 4.2;
else cost += 6.0;
} else if (pPc === prevSpec.thirdPc) {
if (c[vv] - p[vv] === 1) cost -= 2.6;
}
}
}
return cost;
}
function solvePhraseSATB(rawHarmonies, notes, totalPulses, prevPhraseSATB) {
if (!rawHarmonies || !rawHarmonies.length) return [];
var specs = rawHarmonies.map(function (rh, i) {
var nextP = (i + 1 < rawHarmonies.length) ? rawHarmonies[i + 1].seqPulse : totalPulses;
var durPulses = Math.max(0.5, nextP - rh.seqPulse);
var parsed = parseChordSymbol(rh.sym);
var sopranoMidi = null;
for (var k = 0; k < notes.length; k++) {
var n = notes[k];
if (n.seqPulse <= rh.seqPulse + 0.01 && (n.seqPulse + n.durPulses) > rh.seqPulse + 0.01) {
sopranoMidi = n.midi;
break;
}
}
if (sopranoMidi === null && notes.length) {
var bestDist = Infinity;
for (var k2 = 0; k2 < notes.length; k2++) {
var d = Math.abs(notes[k2].seqPulse - rh.seqPulse);
if (d < bestDist) { bestDist = d; sopranoMidi = notes[k2].midi; }
}
}
if (sopranoMidi === null) sopranoMidi = 67;
var isCadentialDom = false;
var canSuspend43 = false;
if (rawHarmonies.length >= 2 && i === rawHarmonies.length - 2) {
var finalParsed = parseChordSymbol(rawHarmonies[rawHarmonies.length - 1].sym);
if (parsed && finalParsed) {
var rootUp5 = (parsed.rootPc - finalParsed.rootPc + 12) % 12 === 7;
var isMajorDom = !parsed.suffix || parsed.suffix === '7' || parsed.suffix === 'sus4' || parsed.suffix === '7sus4';
if ((rootUp5 && isMajorDom) || parsed.suffix === '7' || parsed.suffix === 'sus4' || parsed.suffix === '7sus4') {
isCadentialDom = true;
}
}
}
if (isCadentialDom && (durPulses >= 1.5 || (parsed && (parsed.suffix === 'sus4' || parsed.suffix === '7sus4')))) {
var sus4Pc = (parsed.rootPc + 5) % 12;
var maj3Pc = (parsed.rootPc + 4) % 12;
var midP = rh.seqPulse + durPulses * 0.5;
var melClash = false;
for (var k3 = 0; k3 < notes.length; k3++) {
var nn = notes[k3];
if (nn.seqPulse < midP - 0.01 && (nn.seqPulse + nn.durPulses) > rh.seqPulse + 0.01) {
var mPc = ((nn.midi % 12) + 12) % 12;
var diff = (sus4Pc - mPc + 12) % 12;
if (diff === 1 || diff === 11 || mPc === maj3Pc) { melClash = true; break; }
}
}
if (!melClash) canSuspend43 = true;
}
var spec = analyzeChoraleChord(parsed, {
isCadentialDom: isCadentialDom,
canSuspend43: canSuspend43,
isFinalHarm: i === rawHarmonies.length - 1
});
var cands = enumerateSATBCandidates(spec, sopranoMidi);
return {
harmIdx: rh.harmIdx, seqPulse: rh.seqPulse, sym: rh.sym, fifths: rh.fifths,
durPulses: durPulses, sopranoMidi: sopranoMidi, spec: spec, cands: cands
};
});
var dpCosts = [];
var dpBack = [];
for (var i = 0; i < specs.length; i++) {
var cands = specs[i].cands;
var costs = new Array(cands.length);
var back = new Array(cands.length);
if (i === 0) {
for (var c = 0; c < cands.length; c++) {
var initCost = cands[c].staticScore;
if (prevPhraseSATB) initCost += satbTransitionCost(prevPhraseSATB, cands[c], null) * 0.6;
costs[c] = initCost;
back[c] = -1;
}
} else {
var prevCands = specs[i - 1].cands;
var prevCosts = dpCosts[i - 1];
for (var c2 = 0; c2 < cands.length; c2++) {
var bestVal = Infinity, bestPrev = 0;
for (var p = 0; p < prevCands.length; p++) {
var total = prevCosts[p] + cands[c2].staticScore + satbTransitionCost(prevCands[p], cands[c2], specs[i - 1].spec);
if (total < bestVal) { bestVal = total; bestPrev = p; }
}
costs[c2] = bestVal;
back[c2] = bestPrev;
}
}
dpCosts.push(costs);
dpBack.push(back);
}
var chosen = new Array(specs.length);
var lastIdx = 0;
var finalRow = dpCosts[specs.length - 1];
for (var c3 = 1; c3 < finalRow.length; c3++) {
if (finalRow[c3] < finalRow[lastIdx]) lastIdx = c3;
}
for (var i2 = specs.length - 1; i2 >= 0; i2--) {
chosen[i2] = specs[i2].cands[lastIdx];
lastIdx = dpBack[i2][lastIdx];
}
return specs.map(function (sp, idx) {
var ch = chosen[idx];
var suspension = null;
if (sp.spec.cadenceType === 'sus4-3') {
var thirdPc = sp.spec.thirdPc;
var susVoice = null, toMidi = null;
if (((ch.altoMidi % 12) + 12) % 12 === thirdPc) { susVoice = 'alto'; toMidi = ch.altoMidi; }
else if (((ch.tenorMidi % 12) + 12) % 12 === thirdPc) { susVoice = 'tenor'; toMidi = ch.tenorMidi; }
if (susVoice && toMidi !== null && toMidi + 1 <= ch.sopranoMidi) {
suspension = { voice: susVoice, fromMidi: toMidi + 1, toMidi: toMidi, resolvePulse: sp.seqPulse + sp.durPulses * 0.5 };
} else {
sp.spec.cadenceType = 'V7';
}
}
return {
harmIdx: sp.harmIdx, seqPulse: sp.seqPulse, durPulses: sp.durPulses, sym: sp.sym, fifths: sp.fifths,
cadenceType: sp.spec.cadenceType, spec: sp.spec, voices: ch.voices,
bassMidi: ch.bassMidi, tenorMidi: ch.tenorMidi, altoMidi: ch.altoMidi, sopranoMidi: ch.sopranoMidi,
upperNotes: [ch.tenorMidi, ch.altoMidi], midiNotes: [ch.bassMidi, ch.tenorMidi, ch.altoMidi],
suspension: suspension, cand: ch
};
});
}
function buildChordVoicing(sym, options) {
var o = options || {};
var parsed = parseChordSymbol(sym);
if (!parsed) return null;
var spec = analyzeChoraleChord(parsed, { isCadentialDom: Boolean(o.isCadentialDom), canSuspend43: false });
var sop = Number.isFinite(o.sopranoMidi) ? o.sopranoMidi : (Number.isFinite(o.minMelodyMidi) ? o.minMelodyMidi : 67);
var cands = enumerateSATBCandidates(spec, sop);
var best = cands[0];
if (o.prevSATB) {
var bestCost = Infinity;
cands.forEach(function (c) {
var cost = c.staticScore + satbTransitionCost(o.prevSATB, c, null);
if (cost < bestCost) { bestCost = cost; best = c; }
});
} else {
var bestSt = Infinity;
cands.forEach(function (c) {
if (c.staticScore < bestSt) { bestSt = c.staticScore; best = c; }
});
}
return {
rootStep: parsed.rootStep, rootAlter: parsed.rootAlter, suffix: parsed.suffix, bass: parsed.bass,
spec: spec, bassMidi: best.bassMidi, tenorMidi: best.tenorMidi, altoMidi: best.altoMidi, sopranoMidi: best.sopranoMidi,
voices: best.voices, upperNotes: [best.tenorMidi, best.altoMidi], midiNotes: [best.bassMidi, best.tenorMidi, best.altoMidi]
};
}
function findDiatonicPassingMidi(currMidi, nextMidi, diatonicPcs, lowBound, highBound, avoidPcs) {
var diff = nextMidi - currMidi;
if (Math.abs(diff) !== 3 && Math.abs(diff) !== 4) return null;
var dir = diff > 0 ? 1 : -1;
for (var step = 1; step <= 2; step++) {
var cand = currMidi + dir * step;
if ((dir > 0 && cand >= nextMidi) || (dir < 0 && cand <= nextMidi)) continue;
if (cand <= lowBound || cand >= highBound) continue;
var pc = ((cand % 12) + 12) % 12;
if (diatonicPcs && !diatonicPcs.has(pc)) continue;
if (avoidPcs) {
var clash = false;
avoidPcs.forEach(function (apc) {
var d = (pc - apc + 12) % 12;
if (d === 1 || d === 11) clash = true;
});
if (clash) continue;
}
return cand;
}
return null;
}
function buildPhraseAccompaniment(harmonies, notes, hDef) {
var events = [];
var lastPassingIdx = -2;
for (var i = 0; i < harmonies.length; i++) {
var h = harmonies[i];
var isFinalHarm = i === harmonies.length - 1;
var nextH = (!isFinalHarm) ? harmonies[i + 1] : null;
var bassDur = h.durPulses, tenorDur = h.durPulses, altoDur = h.durPulses;
var bassMidiOnset = h.bassMidi, tenorMidiOnset = h.tenorMidi, altoMidiOnset = h.altoMidi;
if (h.suspension) {
var susDur = Math.max(0.4, h.suspension.resolvePulse - h.seqPulse);
var resDur = Math.max(0.4, (h.seqPulse + h.durPulses) - h.suspension.resolvePulse);
if (h.suspension.voice === 'alto') { altoMidiOnset = h.suspension.fromMidi; altoDur = susDur; }
else { tenorMidiOnset = h.suspension.fromMidi; tenorDur = susDur; }
events.push({
harmIdx: h.harmIdx, seqPulse: h.suspension.resolvePulse, durPulses: resDur,
voices: [{ voice: h.suspension.voice, midi: h.suspension.toMidi }],
notes: [h.suspension.toMidi], isChordChange: false, isFinalHarm: false, kind: 'suspension-resolve'
});
}
if (!isFinalHarm && !h.suspension && nextH && i > 0 && h.durPulses >= 1.0 && (i - lastPassingIdx) >= 2) {
var passPulse = h.seqPulse + h.durPulses - 0.5;
var frac = ((passPulse % 1) + 1) % 1;
if (Math.abs(frac - 0.5) < 0.08) {
var diatonicPcs = getDiatonicPitchClasses(h.fifths || hDef.fifths || 0);
var sopAtPass = h.sopranoMidi;
for (var k = 0; k < notes.length; k++) {
var n = notes[k];
if (n.seqPulse <= passPulse + 0.01 && (n.seqPulse + n.durPulses) > passPulse + 0.01) {
sopAtPass = n.midi;
break;
}
}
var avoidPcs = new Set([((sopAtPass % 12) + 12) % 12, ((altoMidiOnset % 12) + 12) % 12]);
var passBass = findDiatonicPassingMidi(h.bassMidi, nextH.bassMidi, diatonicPcs, 35, tenorMidiOnset);
if (passBass !== null) {
bassDur = Math.max(0.5, h.durPulses - 0.5);
lastPassingIdx = i;
events.push({
harmIdx: h.harmIdx, seqPulse: passPulse, durPulses: 0.5,
voices: [{ voice: 'bass', midi: passBass }], notes: [passBass],
isChordChange: false, isFinalHarm: false, kind: 'passing-tone'
});
} else {
var passTenor = findDiatonicPassingMidi(h.tenorMidi, nextH.tenorMidi, diatonicPcs, bassMidiOnset, altoMidiOnset, avoidPcs);
if (passTenor !== null) {
tenorDur = Math.max(0.5, h.durPulses - 0.5);
lastPassingIdx = i;
events.push({
harmIdx: h.harmIdx, seqPulse: passPulse, durPulses: 0.5,
voices: [{ voice: 'tenor', midi: passTenor }], notes: [passTenor],
isChordChange: false, isFinalHarm: false, kind: 'passing-tone'
});
}
}
}
}
var onsetVoices = [
{ voice: 'bass', midi: bassMidiOnset, durPulses: bassDur },
{ voice: 'tenor', midi: tenorMidiOnset, durPulses: tenorDur },
{ voice: 'alto', midi: altoMidiOnset, durPulses: altoDur }
];
events.push({
harmIdx: h.harmIdx, seqPulse: h.seqPulse, durPulses: h.durPulses,
voices: onsetVoices, notes: onsetVoices.map(function (v) { return v.midi; }),
isChordChange: true, isFinalHarm: isFinalHarm, kind: 'chorale'
});
}
events.sort(function (a, b) { return a.seqPulse - b.seqPulse; });
return events;
}
function harmonyXml(sym) {
var info = buildChordVoicing(sym);
if (!info) return '';
var x = '<harmony><root><root-step>' + info.rootStep + '</root-step>';
if (info.rootAlter) x += '<root-alter>' + info.rootAlter + '</root-alter>';
x += '</root><kind text="' + escXml(info.suffix) + '">' + (KIND_MAP[info.suffix] || 'major') + '</kind>';
if (info.bass) {
var bs = info.bass[0].toUpperCase();
var ba = info.bass.slice(1).startsWith('#') ? 1 : (info.bass.slice(1).startsWith('b') ? -1 : 0);
x += '<bass><bass-step>' + bs + '</bass-step>' + (ba ? '<bass-alter>' + ba + '</bass-alter>' : '') + '</bass>';
}
return x + '</harmony>';
}
function activeIdxs(hymnDef, sIdx) {
var n = hymnDef.stanzaNums.length;
var out = [];
hymnDef.phrases.forEach(function (p, i) {
var sw = p.showWhen || 'all';
if (sw === 'all' || (sw === 'first' && sIdx === 0) || (sw === 'notFirst' && sIdx > 0) ||
(sw === 'last' && sIdx === n - 1) || (sw === 'notLast' && sIdx < n - 1)) {
out.push(i);
}
});
return out;
}
function compilePhraseData(hymnDef, hymnKey, phraseIdx, stanzaIdx, prevPhraseSATB, transposeSemitones) {
var tSemi = Math.max(-6, Math.min(6, Math.round(Number(transposeSemitones) || 0)));
var ph = hymnDef.phrases[phraseIdx];
var lyrics = ph.lyrics[stanzaIdx] || [];
var hasAmen = Boolean(ph.amenMeasure && stanzaIdx === hymnDef.stanzaNums.length - 1);
var measures = hasAmen
? ph.measures.map(function (m, idx) {
return idx === ph.measures.length - 1 ? Object.assign({}, m, { barline: m.barlineAmen || m.barline }) : m;
}).concat([ph.amenMeasure])
: ph.measures;
var basePhFifths = (ph.fifths !== undefined) ? ph.fifths : hymnDef.fifths;
var phBeats = (ph.beats !== undefined) ? ph.beats : hymnDef.beats;
var phBeatType = (ph.beatType !== undefined) ? ph.beatType : hymnDef.beatType;
var phTimeSym = (ph.timeSymbol !== undefined) ? ph.timeSymbol : hymnDef.timeSymbol;
var phPulseScale = (ph.pulseScale !== undefined) ? ph.pulseScale : (hymnDef.pulseScale || 1);
var makeKeyMap = function (fifthsVal) {
var km = { C: 0, D: 0, E: 0, F: 0, G: 0, A: 0, B: 0 };
if (fifthsVal >= 0) { for (var i = 0; i < fifthsVal; i++) km[KEY_SHARPS[i]] = 1; }
else { for (var j = 0; j < -fifthsVal; j++) km[KEY_FLATS[j]] = -1; }
return km;
};
var curOrigFifths = basePhFifths;
var curFifths = tSemi ? transposeFifths(curOrigFifths, tSemi) : curOrigFifths;
var curBeats = phBeats;
var curBeatType = phBeatType;
var curTimeSym = phTimeSym;
var origKmap = makeKeyMap(curOrigFifths);
var transKmap = makeKeyMap(curFifths);
var xml = '<?xml version="1.0" encoding="UTF-8"?><score-partwise version="4.0"><part-list><score-part id="P1"><part-name print-object="no"/></score-part></part-list><part id="P1">';
var cursorPulses = 0;
var lyrPtr = 0;
var notes = [];
var rawHarmonies = [];
var openTieRec = null;
var satbNotesRaw = [];
var hasComposedSATB = false;
var openSatbTies = {};
measures.forEach(function (m, mIdx) {
var mOrigFifths = (m.fifths !== undefined) ? m.fifths : curOrigFifths;
var mFifths = tSemi ? transposeFifths(mOrigFifths, tSemi) : mOrigFifths;
var mBeats = (m.beats !== undefined) ? m.beats : curBeats;
var mBeatType = (m.beatType !== undefined) ? m.beatType : curBeatType;
var mTimeSym = (m.timeSymbol !== undefined) ? m.timeSymbol : curTimeSym;
var mPulseScale = (m.pulseScale !== undefined) ? m.pulseScale : phPulseScale;
var keyChanged = mIdx > 0 && mFifths !== curFifths;
var timeChanged = mIdx > 0 && (mBeats !== curBeats || mBeatType !== curBeatType || mTimeSym !== curTimeSym || Boolean(m.showTime));
if (keyChanged || mOrigFifths !== curOrigFifths) {
curOrigFifths = mOrigFifths;
curFifths = mFifths;
origKmap = makeKeyMap(curOrigFifths);
transKmap = makeKeyMap(curFifths);
}
curBeats = mBeats;
curBeatType = mBeatType;
curTimeSym = mTimeSym;
var origBarAlter = Object.assign({}, origKmap);
var transBarAlter = Object.assign({}, transKmap);
var barPulseCursor = 0;
var isPickupBar = Boolean(m.implicit && mIdx === 0);
var mStartPulse = cursorPulses;
if (Array.isArray(m.satb)) {
hasComposedSATB = true;
m.satb.forEach(function (sv) {
var vName = sv[0] === 0 ? 'bass' : (sv[0] === 1 ? 'tenor' : 'alto');
var sPulse = mStartPulse + sv[1] * mPulseScale;
var dPulses = sv[2] * mPulseScale;
var midi = sv[3] + tSemi;
var tieMask = sv[4] || 0;
var isTieStart = Boolean(tieMask & 1);
var isTieStop = Boolean(tieMask & 2);
if (isTieStop && openSatbTies[vName] && openSatbTies[vName].midi === midi) {
openSatbTies[vName].durPulses += dPulses;
if (!isTieStart) openSatbTies[vName] = null;
} else {
var recS = { voice: vName, seqPulse: sPulse, durPulses: dPulses, midi: midi };
satbNotesRaw.push(recS);
openSatbTies[vName] = isTieStart ? recS : null;
}
});
}
xml += '<measure number="' + (mIdx + 1) + '"' + (m.implicit ? ' implicit="yes"' : '') + '>';
if (mIdx === 0) {
xml += '<attributes><divisions>12</divisions><key><fifths>' + mFifths + '</fifths></key>';
if (m.showTime) {
xml += '<time' + (mTimeSym ? ' symbol="' + mTimeSym + '"' : '') + '><beats>' + mBeats + '</beats><beat-type>' + mBeatType + '</beat-type></time>';
}
xml += '<clef><sign>G</sign><line>2</line></clef></attributes>';
} else if (keyChanged || timeChanged) {
xml += '<attributes>';
if (keyChanged) xml += '<key><fifths>' + mFifths + '</fifths></key>';
if (timeChanged) xml += '<time' + (mTimeSym ? ' symbol="' + mTimeSym + '"' : '') + '><beats>' + mBeats + '</beats><beat-type>' + mBeatType + '</beat-type></time>';
xml += '</attributes>';
}
if (m.words) {
xml += '<direction placement="above"><direction-type><words font-style="italic" font-family="Times New Roman" font-size="11">' + escXml(m.words) + '</words></direction-type></direction>';
}
for (var ni = 0; ni < m.notes.length; ni++) {
var ev = m.notes[ni];
var pitchS = ev[0], durS = ev[1], chordS = ev[2], flagsS = ev[3];
var flags = new Set((flagsS || '').split(/\s+/).filter(Boolean));
var durDiv = TYPE_TO_DIV[durS];
var durPulses = (durDiv / 12) * mPulseScale;
var startPulse = cursorPulses;
var beatInBar = barPulseCursor;
cursorPulses += durPulses;
barPulseCursor += durPulses;
var isTriplet = durS.endsWith('3');
var baseType = isTriplet ? durS.slice(0, -1) : durS.replace('.', '');
var hasDot = durS.endsWith('.');
var tmod = isTriplet ? '<time-modification><actual-notes>3</actual-notes><normal-notes>2</normal-notes></time-modification>' : '';
if (chordS) {
var tChordS = tSemi ? transposeChordSym(chordS, tSemi, curFifths < 0) : chordS;
xml += harmonyXml(tChordS);
rawHarmonies.push({
harmIdx: rawHarmonies.length, seqPulse: startPulse, sym: tChordS,
fifths: curFifths, beatInBar: beatInBar, beatsPerBar: curBeats * (4 / curBeatType) * mPulseScale
});
}
if (pitchS === 'R') {
xml += '<note><rest/><duration>' + durDiv + '</duration><voice>1</voice><type>' + baseType + '</type>' + (hasDot ? '<dot/>' : '') + tmod + '</note>';
continue;
}
var origStep = pitchS[0];
var rest = pitchS.slice(1);
var origAlt = origBarAlter[origStep];
var origExplicit = null;
if (rest.startsWith('#')) {
origAlt = 1;
if (origBarAlter[origStep] !== 1) origExplicit = 'sharp';
origBarAlter[origStep] = 1;
rest = rest.slice(1);
} else if (rest.startsWith('b')) {
origAlt = -1;
if (origBarAlter[origStep] !== -1) origExplicit = 'flat';
origBarAlter[origStep] = -1;
rest = rest.slice(1);
} else if (rest.startsWith('n')) {
origAlt = 0;
if (origBarAlter[origStep] !== 0) origExplicit = 'natural';
origBarAlter[origStep] = 0;
rest = rest.slice(1);
}
var origOctave = Number(rest);
var origMidi = (origOctave + 1) * 12 + STEP_SEMITONE[origStep] + origAlt;
var midi = origMidi + tSemi;
var step = origStep, alter = origAlt, octave = origOctave, explicitAcc = origExplicit;
if (tSemi !== 0) {
var sp = spellMidiForKey(midi, curFifths);
step = sp.step;
alter = sp.alter;
octave = sp.octave;
explicitAcc = null;
if (transBarAlter[step] !== alter) {
explicitAcc = alter === 1 ? 'sharp' : (alter === -1 ? 'flat' : 'natural');
transBarAlter[step] = alter;
}
}
var lyrRaw = lyrics[lyrPtr++] || '';
var tieStart = flags.has('ts') || flags.has('tb');
var tieStop = flags.has('te') || flags.has('tb');
xml += '<note><pitch><step>' + step + '</step>' + (alter ? '<alter>' + alter + '</alter>' : '') + '<octave>' + octave + '</octave></pitch>';
xml += '<duration>' + durDiv + '</duration>';
if (tieStop) xml += '<tie type="stop"/>';
if (tieStart) xml += '<tie type="start"/>';
xml += '<voice>1</voice><type>' + baseType + '</type>' + (hasDot ? '<dot/>' : '') + tmod;
if (explicitAcc) xml += '<accidental>' + explicitAcc + '</accidental>';
if (flags.has('up')) xml += '<stem>up</stem>';
else if (flags.has('down')) xml += '<stem>down</stem>';
if (flags.has('bb')) xml += '<beam number="1">begin</beam>';
else if (flags.has('bc')) xml += '<beam number="1">continue</beam>';
else if (flags.has('be')) xml += '<beam number="1">end</beam>';
if (flags.has('b2b')) xml += '<beam number="2">begin</beam>';
else if (flags.has('b2e')) xml += '<beam number="2">end</beam>';
if (tieStart || tieStop || flags.has('ssa') || flags.has('ssb') || flags.has('se') || flags.has('tupS') || flags.has('tupE') || flags.has('ferm')) {
xml += '<notations>';
if (tieStop) xml += '<tied type="stop"/>';
if (tieStart) xml += '<tied type="start"/>';
if (flags.has('ssa')) xml += '<slur type="start" number="1" placement="above"/>';
if (flags.has('ssb')) xml += '<slur type="start" number="1" placement="below"/>';
if (flags.has('se')) xml += '<slur type="stop" number="1"/>';
if (flags.has('tupS')) xml += '<tuplet type="start" bracket="yes"/>';
if (flags.has('tupE')) xml += '<tuplet type="stop"/>';
if (flags.has('ferm')) xml += '<fermata type="upright"/>';
xml += '</notations>';
}
if (lyrRaw) {
var syllabic = 'single', txt = lyrRaw;
if (txt.startsWith('-') && txt.endsWith('-') && txt.length > 2) { syllabic = 'middle'; txt = txt.slice(1, -1); }
else if (txt.endsWith('-') && txt.length > 1) { syllabic = 'begin'; txt = txt.slice(0, -1); }
else if (txt.startsWith('-') && txt.length > 1) { syllabic = 'end'; txt = txt.slice(1); }
xml += '<lyric number="1"><syllabic>' + syllabic + '</syllabic><text>' + escXml(txt) + '</text></lyric>';
}
xml += '</note>';
var noteIdx = notes.length;
var rec = {
noteIdx: noteIdx, midi: midi, origMidi: origMidi, step: step, alter: alter, octave: octave,
noteType: baseType, seqPulse: startPulse, beatInBar: beatInBar, isPickupBar: isPickupBar,
durPulses: durPulses, playDurPulses: durPulses, isTieStop: tieStop, rawLyric: lyrRaw,
isSlurCont: !lyrRaw && !tieStop
};
notes.push(rec);
if (tieStop && openTieRec && openTieRec.midi === midi) {
openTieRec.playDurPulses += durPulses;
if (!tieStart) openTieRec = null;
} else if (tieStart) {
openTieRec = rec;
}
}
if (m.barline) {
xml += '<barline location="right"><bar-style>' + m.barline + '</bar-style></barline>';
}
xml += '</measure>';
});
xml += '</part></score-partwise>';
var sylTokens = [];
var currentOwner = -1;
notes.forEach(function (n) {
if (n.rawLyric) {
var startsH = n.rawLyric.startsWith('-');
var endsH = n.rawLyric.endsWith('-');
var clean = n.rawLyric.replace(/^-+|-+$/g, '').replace(/\u203f/g, ' ');
currentOwner = sylTokens.length;
sylTokens.push({ text: clean, joinPrev: startsH, endsHyphen: endsH });
}
n.sylTokenIdx = currentOwner;
});
var harmonies = solvePhraseSATB(rawHarmonies, notes, cursorPulses, prevPhraseSATB);
var lastSATB = harmonies.length ? harmonies[harmonies.length - 1].cand : prevPhraseSATB;
var accompEvents;
if (hasComposedSATB && satbNotesRaw.length) {
var satbGroups = new Map();
satbNotesRaw.forEach(function (sn) {
var gKey = Math.round(sn.seqPulse * 1000);
var g = satbGroups.get(gKey);
if (!g) {
g = { seqPulse: sn.seqPulse, voices: [] };
satbGroups.set(gKey, g);
}
g.voices.push({ voice: sn.voice, midi: sn.midi, durPulses: sn.durPulses });
});
var sortedGroups = Array.from(satbGroups.values()).sort(function (a, b) { return a.seqPulse - b.seqPulse; });
var voiceOrder = { bass: 0, tenor: 1, alto: 2 };
var nextHIdx = 0;
accompEvents = sortedGroups.map(function (g, gIdx) {
g.voices.sort(function (a, b) { return (voiceOrder[a.voice] || 0) - (voiceOrder[b.voice] || 0); });
var isChordChange = false;
var hIdx = Math.max(0, nextHIdx - 1);
while (nextHIdx < harmonies.length && harmonies[nextHIdx].seqPulse <= g.seqPulse + 0.04) {
hIdx = harmonies[nextHIdx].harmIdx;
isChordChange = true;
nextHIdx++;
}
var maxDur = 0.25;
g.voices.forEach(function (v) { if (v.durPulses > maxDur) maxDur = v.durPulses; });
return {
harmIdx: hIdx,
seqPulse: g.seqPulse,
durPulses: maxDur,
voices: g.voices,
notes: g.voices.map(function (v) { return v.midi; }),
isChordChange: isChordChange,
isFinalHarm: gIdx === sortedGroups.length - 1,
kind: 'satb'
};
});
harmonies.forEach(function (h) {
var sounding = {};
satbNotesRaw.forEach(function (sn) {
if (sn.seqPulse <= h.seqPulse + 0.04 && (sn.seqPulse + sn.durPulses) > h.seqPulse + 0.01) {
sounding[sn.voice] = sn.midi;
}
});
if (Number.isFinite(sounding.bass)) h.bassMidi = sounding.bass;
if (Number.isFinite(sounding.tenor)) h.tenorMidi = sounding.tenor;
if (Number.isFinite(sounding.alto)) h.altoMidi = sounding.alto;
var vList = [];
if (Number.isFinite(h.bassMidi)) vList.push(h.bassMidi);
if (Number.isFinite(h.tenorMidi)) vList.push(h.tenorMidi);
if (Number.isFinite(h.altoMidi)) vList.push(h.altoMidi);
if (Number.isFinite(h.sopranoMidi)) vList.push(h.sopranoMidi);
if (vList.length) h.voices = vList;
});
} else {
accompEvents = buildPhraseAccompaniment(harmonies, notes, hymnDef);
}
applyPhraseHumanization(notes, accompEvents, hymnDef, hymnKey, phraseIdx, stanzaIdx);
var minMidi = 127, maxMidi = 0;
notes.forEach(function (n) {
if (n.midi < minMidi) minMidi = n.midi;
if (n.midi > maxMidi) maxMidi = n.midi;
});
if (minMidi > maxMidi) { minMidi = 60; maxMidi = 72; }
return {
cacheKey: hymnKey + '|' + phraseIdx + '|' + stanzaIdx + '|t' + tSemi,
hymnKey: hymnKey, phraseIdx: phraseIdx, stanzaIdx: stanzaIdx, transposeSemitones: tSemi,
keyFifths: transposeFifths(basePhFifths, tSemi),
keyName: keyNameFromFifths(transposeFifths(basePhFifths, tSemi)),
xml: xml, notes: notes, harmonies: harmonies, accompEvents: accompEvents,
lastSATB: lastSATB, sylTokens: sylTokens,
lineText: (ph.lines && ph.lines[stanzaIdx]) ? ph.lines[stanzaIdx] : '',
totalPulses: cursorPulses,
minMidi: minMidi, maxMidi: maxMidi
};
}
function midiVelToNorm(midiVel) {
return Math.max(1, Math.min(127, Math.round(midiVel))) / 127;
}
var HYMN_HUMANIZE = {
timingMs: 6.0,
jitterMs: 2.0,
rubatoMs: 10.0,
chordSpreadMs: 12.0,
melodyLeadMs: 8.0,
velocityAmount: 8.0,
lengthPct: 5.0
};
function hashSeedString(str) {
var h = 2166136261 >>> 0;
for (var i = 0; i < str.length; i++) {
h ^= str.charCodeAt(i);
h = Math.imul(h, 16777619);
}
return h >>> 0;
}
function makeSeededRng(seedInt) {
var s = (seedInt >>> 0) || 1;
var next = function () {
s = (s + 0x6D2B79F5) >>> 0;
var t = Math.imul(s ^ (s >>> 15), 1 | s);
t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
};
var gauss = function (mean, sd) {
if (!sd) return mean;
var u1 = Math.max(1e-9, next());
var u2 = next();
return mean + sd * Math.sqrt(-2 * Math.log(u1)) * Math.cos(2 * Math.PI * u2);
};
return { next: next, gauss: gauss };
}
function createSmoothCurve(rng, periodBeats, sampleBeats, targetSd) {
var period = Math.max(0.25, periodBeats || 4.0);
if (!sampleBeats.length || targetSd <= 0) return function () { return 0; };
var minB = Infinity, maxB = -Infinity;
for (var i = 0; i < sampleBeats.length; i++) {
if (sampleBeats[i] < minB) minB = sampleBeats[i];
if (sampleBeats[i] > maxB) maxB = sampleBeats[i];
}
var lo = Math.floor(minB / period) - 1;
var hi = Math.ceil(maxB / period) + 1;
var knots = {};
for (var k = lo; k <= hi; k++) knots[k] = rng.gauss(0, 1);
var rawAt = function (beat) {
var x = beat / period;
var k0 = Math.floor(x);
var frac = x - k0;
var a = knots[k0] != null ? knots[k0] : 0;
var b = knots[k0 + 1] != null ? knots[k0 + 1] : a;
var w = 0.5 - 0.5 * Math.cos(Math.PI * frac);
return a + (b - a) * w;
};
var rawVals = sampleBeats.map(rawAt);
var mean = rawVals.reduce(function (acc, v) { return acc + v; }, 0) / rawVals.length;
var variance = rawVals.reduce(function (acc, v) { var d = v - mean; return acc + d * d; }, 0) / rawVals.length;
var sd = Math.sqrt(variance);
var scale = sd > 1e-9 ? (targetSd / sd) : 0;
return function (beat) { return scale ? (rawAt(beat) - mean) * scale : 0; };
}
function applyPhraseHumanization(notes, accompEvents, hymnDef, hymnKey, phraseIdx, stanzaIdx) {
var st = HYMN_HUMANIZE;
var rng = makeSeededRng(hashSeedString(String(hymnKey) + ':' + phraseIdx + ':' + stanzaIdx));
var groupMap = new Map();
var ensureGroup = function (seqPulse, beatInBar, isPickupBar) {
var key = Math.round(seqPulse * 1000);
var g = groupMap.get(key);
if (!g) {
g = { seqPulse: seqPulse, beatInBar: beatInBar || 0, isPickupBar: Boolean(isPickupBar), items: [] };
groupMap.set(key, g);
}
return g;
};
(notes || []).forEach(function (n) {
if (n.isTieStop) return;
ensureGroup(n.seqPulse, n.beatInBar, n.isPickupBar).items.push({ kind: 'melody', midi: n.midi, ref: n });
});
(accompEvents || []).forEach(function (ev) {
var g = ensureGroup(ev.seqPulse, 0, false);
(ev.voices || []).forEach(function (v) {
g.items.push({ kind: 'accomp', midi: v.midi, ref: v });
});
});
var groups = Array.from(groupMap.values()).sort(function (a, b) { return a.seqPulse - b.seqPulse; });
if (!groups.length) return;
var sampleBeats = groups.map(function (g) { return g.seqPulse; });
var wander = createSmoothCurve(rng, 4.0, sampleBeats, st.timingMs * 0.5);
var wanderSlow = createSmoothCurve(rng, 16.0, sampleBeats, st.timingMs * 0.28);
var velSwell = createSmoothCurve(rng, 8.0, sampleBeats, st.velocityAmount * 0.32);
var nGrp = groups.length;
var rubatoPhase = rng.next() * Math.PI * 2;
var barPulses = (hymnDef.beats || 4) * (4 / (hymnDef.beatType || 4)) * (hymnDef.pulseScale || 1);
var halfBar = barPulses * 0.5;
var maxShift = Math.min(60, st.timingMs * 1.6 + st.rubatoMs * 0.8 + st.jitterMs * 1.5 + 2.0);
var lenSd = st.lengthPct / 100;
var fingerSd = Math.min(1.2, (st.chordSpreadMs + st.melodyLeadMs) * 0.08);
groups.forEach(function (g, gi) {
var pos = nGrp > 1 ? gi / (nGrp - 1) : 0;
var arch = -0.35 * st.rubatoMs * Math.sin(pos * Math.PI);
var settle = pos > 0.85 ? st.rubatoMs * ((pos - 0.85) / 0.15) : 0;
var drift = 0.25 * st.rubatoMs * Math.sin(pos * Math.PI * 3.0 + rubatoPhase);
var rubatoMs = arch + settle + drift;
var anchor = 1.0;
if (!g.isPickupBar) {
if (Math.abs(g.beatInBar) < 0.06) anchor = 0.55;
else if (barPulses >= 3.5 && Math.abs(g.beatInBar - halfBar) < 0.06) anchor = 0.75;
else if (Math.abs(g.beatInBar - Math.round(g.beatInBar)) < 0.06) anchor = 0.85;
}
var sharedMs = (wander(g.seqPulse) + wanderSlow(g.seqPulse)) * anchor +
rng.gauss(0, st.jitterMs) * anchor + rubatoMs;
var swellVel = velSwell(g.seqPulse);
var items = g.items;
var pMin = Infinity, pMax = -Infinity;
items.forEach(function (it) {
if (it.midi < pMin) pMin = it.midi;
if (it.midi > pMax) pMax = it.midi;
});
var pRange = Math.max(1, pMax - pMin);
var rawOffsets = items.map(function (it) {
if (items.length < 2) return 0;
var norm = (it.midi - pMin) / pRange;
return st.chordSpreadMs * (norm - 0.5) - st.melodyLeadMs * norm;
});
var meanOff = rawOffsets.reduce(function (acc, v) { return acc + v; }, 0) / rawOffsets.length;
items.forEach(function (it, idx) {
var rollMs = items.length > 1
? (rawOffsets[idx] - meanOff) + rng.gauss(0, fingerSd)
: 0;
var clampedShared = Math.max(-maxShift, Math.min(maxShift, sharedMs));
var clampedTotal = Math.max(-maxShift, Math.min(maxShift, sharedMs + rollMs));
var durFactor = 1.0 + Math.max(-2.5 * lenSd, Math.min(2.5 * lenSd, rng.gauss(0, lenSd)));
var velDelta = swellVel + rng.gauss(0, st.velocityAmount * 0.25);
it.ref.humanSharedMs = clampedShared;
it.ref.humanRollMs = clampedTotal - clampedShared;
it.ref.humanTotalMs = clampedTotal;
it.ref.humanDurFactor = durFactor;
it.ref.humanVelDelta = velDelta;
});
});
}
function humanizeMelodyNote(n, idx, allNotes, hymnDef) {
var total = Math.max(1, allNotes.length - 1);
var pos = idx / total;
var metric = 0;
if (n.isPickupBar) {
metric = -1.8;
} else if (Math.abs(n.beatInBar) < 0.06) {
metric = +2.6;
} else {
var barPulses = hymnDef.beats * (4 / hymnDef.beatType) * (hymnDef.pulseScale || 1);
var halfBar = barPulses * 0.5;
metric = Math.abs(n.beatInBar - halfBar) < 0.06 ? +1.0 : -1.5;
}
var arch = Math.sin(Math.pow(pos, 0.86) * Math.PI);
var phraseShape = arch * 3.0 - (idx === allNotes.length - 1 ? 1.5 : 0.4);
var prevMidi = idx > 0 ? allNotes[idx - 1].midi : n.midi;
var contour = Math.max(-4, Math.min(4, n.midi - prevMidi)) * 0.45;
var aftertouchBoost = (liveAftertouch - 0.38) * 3.2;
var velDelta = n.humanVelDelta || 0;
var sopMidiVel = Math.max(81, Math.min(97, Math.round(89.5 + metric + phraseShape + contour + aftertouchBoost + velDelta)));
var offsetMs = n.humanTotalMs || 0;
return {
velocity: midiVelToNorm(sopMidiVel),
midiVel: sopMidiVel,
microOffsetSec: offsetMs / 1000,
durMult: n.humanDurFactor || 1.0
};
}
function computeChoraleVoiceVelocity(voice, ev, vObj) {
var atShift = (liveAftertouch - 0.38) * 3.0;
var cadenceLift = ev.isFinalHarm ? 1.5 : 0;
var velDelta = (vObj && vObj.humanVelDelta) ? vObj.humanVelDelta : 0;
if (voice === 'bass') {
var base = ev.kind === 'passing-tone' ? 73 : 75;
return midiVelToNorm(Math.max(68, Math.min(83, Math.round(base + cadenceLift + atShift + velDelta))));
}
if (voice === 'alto' || voice === 'tenor') {
var baseInner = 63;
if (ev.kind === 'passing-tone') baseInner = 61;
else if (ev.kind === 'suspension-resolve') baseInner = 60;
return midiVelToNorm(Math.max(56, Math.min(70, Math.round(baseInner + (ev.isFinalHarm ? 1 : 0) + atShift + velDelta))));
}
return midiVelToNorm(Math.max(81, Math.min(97, Math.round(89.5 + atShift + velDelta))));
}
function triggerAccompEvent(ev, baseAudioTime, secPerPulse, opts) {
if (!audioCtx || !ev) return 0;
var o = opts || {};
var now = audioCtx.currentTime;
var eventStart = Math.max(now + 0.002, baseAudioTime);
var voices = (Array.isArray(ev.voices) && ev.voices.length)
? ev.voices
: (ev.notes || []).map(function (m, idx) {
return { voice: idx === 0 ? 'bass' : (idx === 1 ? 'tenor' : 'alto'), midi: m, durPulses: ev.durPulses || 1.0 };
});
var durMult = o.durMult != null ? o.durMult : 0.995;
var pedaled = Boolean(o.pedaled);
if (ev.isChordChange && !o.ignoreMix) {
cycleSustainPedal(eventStart);
}
var maxDurSec = 0.25;
voices.forEach(function (v) {
var vPulses = v.durPulses != null ? v.durPulses : (ev.durPulses || 1.0);
var vDurFactor = v.humanDurFactor || 1.0;
var durSec = Math.max(0.18, vPulses * secPerPulse * durMult * vDurFactor);
if (durSec > maxDurSec) maxDurSec = durSec;
var vel = computeChoraleVoiceVelocity(v.voice, ev, v);
var hand = v.voice === 'soprano' ? 'rh' : 'lh';
var offsetMs = (v.humanSharedMs || 0) + (v.humanRollMs || 0);
var vStart = Math.max(now + 0.002, eventStart + offsetMs / 1000);
var vPedaled = pedaled || (vPulses >= 0.72 && !o.ignoreMix);
schedulePianoVoice(v.midi, vStart, durSec, vel, {
hand: hand, voice: v.voice, pedaled: vPedaled, ignoreMix: Boolean(o.ignoreMix)
});
});
return maxDurSec;
}
window.__HM_AUDIO__ = {
STEP_SEMITONE: STEP_SEMITONE,
ensureAudioContext: ensureAudioContext,
unlockAudio: unlockAudio,
syncAudioSessionCategory: syncAudioSessionCategory,
prefetchSampleBytes: prefetchSampleBytes,
warmupSamples: warmupSamples,
ensurePianoReady: ensurePianoReady,
getSampleLoadState: function () { return sampleLoadState; },
onSampleStateChange: onSampleStateChange,
getAudioContext: function () { return audioCtx; },
getConvolverNode: function () { return reverbNode; },
getWetGain: function () { return wetGain; },
getVisualAudioTime: getVisualAudioTime,
applyLiveAftertouch: applyLiveAftertouch,
sendMidiCC64: sendMidiCC64,
setEngineSettings: setEngineSettings,
getEngineSettings: getEngineSettings,
transposeFifths: transposeFifths,
keyNameFromFifths: keyNameFromFifths,
midiToNoteLabel: midiToNoteLabel,
midiToFreq: midiToFreq,
activeIdxs: activeIdxs,
compilePhraseData: compilePhraseData,
solvePhraseSATB: solvePhraseSATB,
hasParallelFifthOrOctave: hasParallelFifthOrOctave,
buildChordVoicing: buildChordVoicing,
buildPhraseAccompaniment: buildPhraseAccompaniment,
humanizeMelodyNote: humanizeMelodyNote,
triggerAccompEvent: triggerAccompEvent,
schedulePianoVoice: schedulePianoVoice,
scheduleIntonationCadence: scheduleIntonationCadence,
releasePianoNaturally: releasePianoNaturally,
dampPianoQuickly: dampPianoQuickly,
auditionSingleNote: auditionSingleNote,
auditionChord: auditionChord,
getMidiLog: function () { return midiEventLog.slice(); },
clearMidiLog: function () { midiEventLog.length = 0; }
};
})();
(function () {
'use strict';
var TOLERANCES = { easy: 50, normal: 30, choir: 15 };
var MIN_HZ = 75;
var MAX_HZ = 900;
var RMS_FLOOR = 0.012;
var CLARITY_FLOOR = 0.84;
var micStream = null;
var micSource = null;
var analyser = null;
var timeBuf = null;
var micDeviceId = '';
var micActive = false;
var medianBuf = [];
var emaMidi = null;
var pitchHistory = []; 
var toleranceMode = 'normal';
var latencyOffsetMs = 50;
function freqToMidi(f) {
return 69 + 12 * (Math.log(f / 440) / Math.LN2);
}
function chromaDiffCents(detectedMidi, targetMidi) {
var rawSemis = detectedMidi - targetMidi;
var wrapped = ((((rawSemis + 6) % 12) + 12) % 12) - 6;
return wrapped * 100;
}
function wrapMidiNear(detectedMidi, refMidi) {
if (!Number.isFinite(detectedMidi) || !Number.isFinite(refMidi)) return detectedMidi;
var diff = chromaDiffCents(detectedMidi, refMidi) / 100;
return refMidi + diff;
}
var nsdfScratch = null;
function detectPitchMPM(buf, sampleRate) {
var n = buf.length;
var sumSq = 0;
for (var i = 0; i < n; i++) sumSq += buf[i] * buf[i];
var rms = Math.sqrt(sumSq / n);
if (rms < RMS_FLOOR) return { rms: rms, freq: null, midi: null, clarity: 0 };
var minLag = Math.max(8, Math.floor(sampleRate / MAX_HZ));
var maxLag = Math.min(Math.floor(n / 2), Math.ceil(sampleRate / MIN_HZ));
if (maxLag <= minLag + 4) return { rms: rms, freq: null, midi: null, clarity: 0 };
if (!nsdfScratch || nsdfScratch.length < maxLag + 1) {
nsdfScratch = new Float32Array(maxLag + 1);
}
var nsdf = nsdfScratch;
var step = sampleRate >= 40000 ? 2 : 1;
for (var tau = minLag; tau <= maxLag; tau++) {
var acf = 0;
var mNorm = 0;
var limit = n - tau;
for (var j = 0; j < limit; j += step) {
var a = buf[j];
var b = buf[j + tau];
acf += a * b;
mNorm += a * a + b * b;
}
nsdf[tau] = mNorm > 0 ? (2 * acf) / mNorm : 0;
}
var peaks = [];
var inPos = false;
var curMaxTau = minLag;
var curMaxVal = -1;
var globalMax = 0;
for (var t = minLag; t <= maxLag; t++) {
var v = nsdf[t];
if (v > 0) {
if (!inPos) {
inPos = true;
curMaxTau = t;
curMaxVal = v;
} else if (v > curMaxVal) {
curMaxTau = t;
curMaxVal = v;
}
} else if (inPos) {
if (curMaxVal > 0.25) {
peaks.push({ tau: curMaxTau, val: curMaxVal });
if (curMaxVal > globalMax) globalMax = curMaxVal;
}
inPos = false;
}
}
if (inPos && curMaxVal > 0.25) {
peaks.push({ tau: curMaxTau, val: curMaxVal });
if (curMaxVal > globalMax) globalMax = curMaxVal;
}
if (!peaks.length || globalMax < CLARITY_FLOOR) {
return { rms: rms, freq: null, midi: null, clarity: globalMax };
}
var threshold = globalMax * 0.90;
var chosen = peaks[0];
for (var k = 0; k < peaks.length; k++) {
if (peaks[k].val >= threshold) { chosen = peaks[k]; break; }
}
var bestTau = chosen.tau;
if (bestTau > minLag && bestTau < maxLag) {
var yL = nsdf[bestTau - 1];
var yC = nsdf[bestTau];
var yR = nsdf[bestTau + 1];
var denom = 2 * (2 * yC - yL - yR);
if (Math.abs(denom) > 1e-6) {
bestTau += (yL - yR) / denom;
}
}
var freq = sampleRate / bestTau;
if (freq < MIN_HZ || freq > MAX_HZ || !isFinite(freq)) {
return { rms: rms, freq: null, midi: null, clarity: chosen.val };
}
return { rms: rms, freq: freq, midi: freqToMidi(freq), clarity: chosen.val };
}
function smoothMidi(rawMidi) {
if (!Number.isFinite(rawMidi)) {
medianBuf.length = 0;
emaMidi = null;
return null;
}
medianBuf.push(rawMidi);
if (medianBuf.length > 3) medianBuf.shift();
var sorted = medianBuf.slice().sort(function (a, b) { return a - b; });
var med = sorted[Math.floor(sorted.length / 2)];
if (emaMidi === null || Math.abs(med - emaMidi) > 9) {
emaMidi = med;
} else {
emaMidi = emaMidi * 0.65 + med * 0.35;
}
return emaMidi;
}
function startMic(deviceId) {
if (micActive && (!deviceId || deviceId === micDeviceId)) return Promise.resolve(true);
if (!navigator.mediaDevices || !navigator.mediaDevices.getUserMedia) {
return Promise.reject(new Error('Tu navegador no permite acceso al micr\u00f3fono.'));
}
stopMic();
var audioEngine = window.__HM_AUDIO__;
if (audioEngine && typeof audioEngine.syncAudioSessionCategory === 'function') {
audioEngine.syncAudioSessionCategory(true);
}
var ctx = audioEngine ? audioEngine.ensureAudioContext() : null;
if (!ctx) return Promise.reject(new Error('AudioContext no disponible.'));
if (ctx.state !== 'running') {
try { var rp = ctx.resume(); if (rp && rp.catch) rp.catch(function () {}); } catch (_) {}
}
var constraints = {
audio: {
echoCancellation: true,
noiseSuppression: false,
autoGainControl: false
}
};
if (deviceId) constraints.audio.deviceId = { exact: deviceId };
return navigator.mediaDevices.getUserMedia(constraints).then(function (stream) {
micStream = stream;
micDeviceId = deviceId || '';
micSource = ctx.createMediaStreamSource(stream);
analyser = ctx.createAnalyser();
analyser.fftSize = 2048;
micSource.connect(analyser);
timeBuf = new Float32Array(analyser.fftSize);
micActive = true;
medianBuf.length = 0;
emaMidi = null;
return true;
}).catch(function (err) {
if (audioEngine && typeof audioEngine.syncAudioSessionCategory === 'function') {
audioEngine.syncAudioSessionCategory(false);
}
throw err;
});
}
function stopMic() {
var wasActive = micActive || Boolean(micStream);
micActive = false;
if (micSource) { try { micSource.disconnect(); } catch (_) {} micSource = null; }
analyser = null;
timeBuf = null;
if (micStream) {
try {
micStream.getTracks().forEach(function (t) { t.stop(); });
} catch (_) {}
micStream = null;
}
medianBuf.length = 0;
emaMidi = null;
if (wasActive && window.__HM_AUDIO__ && typeof window.__HM_AUDIO__.syncAudioSessionCategory === 'function') {
window.__HM_AUDIO__.syncAudioSessionCategory(false);
}
}
function listMicDevices() {
if (!navigator.mediaDevices || !navigator.mediaDevices.enumerateDevices) {
return Promise.resolve([]);
}
return navigator.mediaDevices.enumerateDevices().then(function (devs) {
return devs.filter(function (d) { return d.kind === 'audioinput'; });
}).catch(function () { return []; });
}
function sampleCurrentPitch() {
if (!micActive || !analyser || !timeBuf) return null;
var audioEngine = window.__HM_AUDIO__;
var ctx = audioEngine ? audioEngine.getAudioContext() : null;
var sr = ctx ? ctx.sampleRate : 48000;
analyser.getFloatTimeDomainData(timeBuf);
var res = detectPitchMPM(timeBuf, sr);
var sm = smoothMidi(res.midi);
return {
rms: res.rms,
clarity: res.clarity,
freq: res.freq,
rawMidi: res.midi,
midi: sm
};
}
function clearHistory() {
pitchHistory.length = 0;
}
function recordPitchSample(pulse, detectedMidi, targetMidi) {
if (!Number.isFinite(detectedMidi)) return null;
var cents = Number.isFinite(targetMidi) ? chromaDiffCents(detectedMidi, targetMidi) : 0;
var tol = TOLERANCES[toleranceMode] || 30;
var ok = Number.isFinite(targetMidi) ? (Math.abs(cents) <= tol) : true;
pitchHistory.push({
pulse: pulse,
midi: detectedMidi,
wrappedMidi: Number.isFinite(targetMidi) ? wrapMidiNear(detectedMidi, targetMidi) : detectedMidi,
cents: cents,
ok: ok
});
if (pitchHistory.length > 420) pitchHistory.shift();
return { cents: cents, ok: ok, tol: tol };
}
function summarizeEchoAttempt() {
if (pitchHistory.length < 4) {
return { status: 'quiet', message: 'No se detect\u00f3 voz suficiente \u2014 ac\u00e9rcate un poco al micr\u00f3fono.' };
}
var okCount = 0;
var sumCents = 0;
for (var i = 0; i < pitchHistory.length; i++) {
if (pitchHistory[i].ok) okCount++;
sumCents += pitchHistory[i].cents;
}
var ratio = okCount / pitchHistory.length;
var avgCents = sumCents / pitchHistory.length;
if (ratio >= 0.68) {
return { status: 'good', ratio: ratio, avgCents: avgCents, message: '\u00a1Muy bien en afinaci\u00f3n! (' + Math.round(ratio * 100) + '%)' };
}
if (avgCents < -35) {
return { status: 'flat', ratio: ratio, avgCents: avgCents, message: 'Un poco grave \u2014 \u00bfmuy alto? Prueba bajar 2 semitonos.' };
}
if (avgCents > 35) {
return { status: 'sharp', ratio: ratio, avgCents: avgCents, message: 'Ligeramente agudo \u2014 relaja la respiraci\u00f3n y repite.' };
}
return { status: 'retry', ratio: ratio, avgCents: avgCents, message: 'Buen avance (' + Math.round(ratio * 100) + '%) \u2014 repite la frase.' };
}
function renderPitchRibbon(canvas, compiled, currentPulse, isActivePlay, opts) {
if (!canvas || !compiled || !compiled.notes || !compiled.notes.length) return;
var o = opts || {};
var rect = canvas.getBoundingClientRect();
var cssW = Math.max(240, Math.round(rect.width || canvas.clientWidth || 600));
var cssH = Math.max(66, Math.round(rect.height || canvas.clientHeight || 76));
var dpr = Math.min(2, window.devicePixelRatio || 1);
if (canvas.width !== cssW * dpr || canvas.height !== cssH * dpr) {
canvas.width = cssW * dpr;
canvas.height = cssH * dpr;
}
var ctx = canvas.getContext('2d');
if (!ctx) return;
ctx.save();
ctx.scale(dpr, dpr);
ctx.clearRect(0, 0, cssW, cssH);
var isDark = Boolean(o.darkMode);
ctx.fillStyle = isDark ? 'rgba(30, 24, 18, 0.92)' : 'rgba(255, 250, 238, 0.92)';
ctx.fillRect(0, 0, cssW, cssH);
var minM = (compiled.minMidi || 60) - 2.5;
var maxM = (compiled.maxMidi || 72) + 2.5;
if (maxM - minM < 8) {
var mid = (minM + maxM) * 0.5;
minM = mid - 4;
maxM = mid + 4;
}
var padL = 10, padR = 10, padT = 10, padB = 18;
var plotW = Math.max(10, cssW - padL - padR);
var plotH = Math.max(10, cssH - padT - padB);
var totalP = Math.max(0.5, compiled.totalPulses || 4);
function xForPulse(p) { return padL + (Math.max(0, Math.min(totalP, p)) / totalP) * plotW; }
function yForMidi(m) {
var frac = (m - minM) / (maxM - minM);
return padT + (1 - Math.max(0, Math.min(1, frac))) * plotH;
}
ctx.strokeStyle = isDark ? 'rgba(235, 208, 127, 0.14)' : 'rgba(169, 129, 52, 0.16)';
ctx.lineWidth = 1;
for (var g = Math.ceil(minM); g <= Math.floor(maxM); g += 2) {
var gy = Math.round(yForMidi(g)) + 0.5;
ctx.beginPath();
ctx.moveTo(padL, gy);
ctx.lineTo(cssW - padR, gy);
ctx.stroke();
}
var notes = compiled.notes;
var tokens = compiled.sylTokens || [];
ctx.strokeStyle = isDark ? 'rgba(235, 208, 127, 0.35)' : 'rgba(155, 28, 49, 0.28)';
ctx.lineWidth = 2;
for (var i = 0; i < notes.length - 1; i++) {
if (notes[i + 1].isSlurCont || notes[i + 1].isTieStop) {
ctx.beginPath();
ctx.moveTo(xForPulse(notes[i].seqPulse + notes[i].durPulses * 0.9), yForMidi(notes[i].midi));
ctx.lineTo(xForPulse(notes[i + 1].seqPulse + 0.05), yForMidi(notes[i + 1].midi));
ctx.stroke();
}
}
ctx.font = '600 10px Inter, system-ui, sans-serif';
ctx.textAlign = 'left';
for (var j = 0; j < notes.length; j++) {
var n = notes[j];
var x0 = xForPulse(n.seqPulse);
var x1 = Math.max(x0 + 5, xForPulse(n.seqPulse + n.durPulses) - 2);
var y = yForMidi(n.midi);
var isPast = isActivePlay && (n.seqPulse + n.durPulses <= currentPulse);
var isCur = isActivePlay && (n.seqPulse <= currentPulse + 0.02) && (n.seqPulse + n.durPulses > currentPulse);
var barColor = isCur
? (o.curPitchOk ? '#15803d' : '#9b1c31')
: isPast
? (isDark ? 'rgba(235, 208, 127, 0.55)' : 'rgba(155, 28, 49, 0.42)')
: (isDark ? 'rgba(235, 208, 127, 0.30)' : 'rgba(169, 129, 52, 0.34)');
ctx.fillStyle = barColor;
var bh = isCur ? 8 : 6;
ctx.beginPath();
if (typeof ctx.roundRect === 'function') {
ctx.roundRect(x0, y - bh * 0.5, x1 - x0, bh, 3);
} else {
ctx.rect(x0, y - bh * 0.5, x1 - x0, bh);
}
ctx.fill();
if (n.rawLyric && n.sylTokenIdx >= 0 && tokens[n.sylTokenIdx]) {
ctx.fillStyle = isCur
? (isDark ? '#fde68a' : '#7a1222')
: (isDark ? 'rgba(245, 236, 214, 0.72)' : 'rgba(60, 42, 26, 0.72)');
ctx.fillText(tokens[n.sylTokenIdx].text, x0, cssH - 4, Math.max(18, x1 - x0 + 6));
}
}
var px = xForPulse(currentPulse || 0);
ctx.strokeStyle = isDark ? 'rgba(250, 204, 21, 0.85)' : 'rgba(181, 141, 61, 0.92)';
ctx.lineWidth = 2;
ctx.beginPath();
ctx.moveTo(px, 3);
ctx.lineTo(px, cssH - 14);
ctx.stroke();
if (pitchHistory.length > 1) {
for (var p = 1; p < pitchHistory.length; p++) {
var h0 = pitchHistory[p - 1];
var h1 = pitchHistory[p];
if (Math.abs(h1.pulse - h0.pulse) > 0.6) continue;
ctx.strokeStyle = h1.ok ? '#16a34a' : '#d97706';
ctx.lineWidth = 2.6;
ctx.beginPath();
ctx.moveTo(xForPulse(h0.pulse), yForMidi(h0.wrappedMidi));
ctx.lineTo(xForPulse(h1.pulse), yForMidi(h1.wrappedMidi));
ctx.stroke();
}
var last = pitchHistory[pitchHistory.length - 1];
ctx.fillStyle = last.ok ? '#16a34a' : '#d97706';
ctx.beginPath();
ctx.arc(xForPulse(last.pulse), yForMidi(last.wrappedMidi), 4.2, 0, Math.PI * 2);
ctx.fill();
}
ctx.restore();
}
function suggestTransposition(hymnMinMidi, hymnMaxMidi, userRange) {
if (!Number.isFinite(hymnMinMidi) || !Number.isFinite(hymnMaxMidi) ||
!userRange || !Number.isFinite(userRange.minMidi) || !Number.isFinite(userRange.maxMidi)) {
return null;
}
var uMin = userRange.minMidi;
var uMax = userRange.maxMidi;
function overflowCost(shift) {
var best = Infinity;
[-12, 0, 12].forEach(function (oct) {
var lo = hymnMinMidi + shift + oct;
var hi = hymnMaxMidi + shift + oct;
var overLow = Math.max(0, uMin - lo);
var overHigh = Math.max(0, hi - uMax);
var cost = overLow * overLow + overHigh * overHigh;
if (cost < best) best = cost;
});
return best;
}
var origCost = overflowCost(0);
if (origCost <= 1.0) {
return { status: 'ok', semitones: 0, label: 'C\u00f3modo en tono original' };
}
var bestShift = 0;
var bestCost = origCost;
for (var s = -6; s <= 6; s++) {
if (s === 0) continue;
var c = overflowCost(s) + Math.abs(s) * 0.04;
if (c < bestCost) {
bestCost = c;
bestShift = s;
}
}
if (bestShift === 0) {
return { status: 'ok', semitones: 0, label: 'C\u00f3modo en tono original' };
}
var sign = bestShift > 0 ? '+' : '';
return {
status: 'shift',
semitones: bestShift,
label: 'Sugerencia para tu voz: ' + sign + bestShift + ' st'
};
}
window.__HM_COACH__ = {
startMic: startMic,
stopMic: stopMic,
isMicActive: function () { return micActive; },
getMicDeviceId: function () { return micDeviceId; },
listMicDevices: listMicDevices,
sampleCurrentPitch: sampleCurrentPitch,
clearHistory: clearHistory,
recordPitchSample: recordPitchSample,
summarizeEchoAttempt: summarizeEchoAttempt,
renderPitchRibbon: renderPitchRibbon,
chromaDiffCents: chromaDiffCents,
getToleranceCents: function () { return TOLERANCES[toleranceMode] || 30; },
setToleranceMode: function (m) { if (TOLERANCES[m]) toleranceMode = m; },
getToleranceMode: function () { return toleranceMode; },
setLatencyOffsetMs: function (ms) { latencyOffsetMs = Math.max(-50, Math.min(200, Number(ms) || 0)); },
getLatencyOffsetMs: function () { return latencyOffsetMs; },
suggestTransposition: suggestTransposition
};
})();
(function () {
'use strict';
var VEROVIO_URL = 'https://www.verovio.org/javascript/latest/verovio-toolkit-wasm.js';
var PREF_KEY = 'hm_prefs_v1';
var RING_CIRCUM = 282.74;
var AUDIO_LOOKAHEAD_SEC = 0.145;
var STANZA_BREATH_PULSES = 1.0;
var DAVID_URI = '';
var SVG_NS = 'http://www.w3.org/2000/svg';
var SUPERGROUPS = [
{
id: 'anio',
title: 'A\u00f1o de la Iglesia',
sub: 'Adviento a Ocasiones',
sections: [
'Adviento', 'Navidad', 'Epifan\u00eda', 'Cuaresma', 'Semana Santa',
'Pascua', 'Ascensi\u00f3n', 'Pentecost\u00e9s', 'Sant\u00edsima Trinidad',
'Reforma', 'Segunda Venida', 'Fiestas del Se\u00f1or', 'Ocasiones Especiales'
]
},
{
id: 'culto',
title: 'El Servicio Divino',
sub: 'Liturgia y Santa Cena',
sections: [
'Salmos', 'Apertura', 'Confesi\u00f3n', 'Kyrie', 'Gloria in Excelsis',
'Aleluya', 'Credo', 'Oraci\u00f3n de la Iglesia', 'Ofrenda y Ofertorio',
'Sanctus', 'Padrenuestro', 'Doxolog\u00eda', 'La Paz del Se\u00f1or',
'Agnus Dei', 'Santa Cena', 'Clausura'
]
},
{
id: 'oficio',
title: 'Oraci\u00f3n Diaria y C\u00e1nticos',
sub: 'Ma\u00f1ana, C\u00e1nticos, Noche',
sections: ['Ma\u00f1ana', 'C\u00e1nticos B\u00edblicos', 'Noche']
},
{
id: 'vida',
title: 'Vida Cristiana y Doctrina',
sub: 'Fe, Consuelo, Alabanza',
sections: [
'Santo Bautismo', 'Redentor', 'Justificaci\u00f3n', 'Iglesia',
'Palabra de Dios', 'Vida Bautismal', 'Comuni\u00f3n con Cristo',
'Fe y Confianza', 'Cruz y Consuelo', 'Oraci\u00f3n', 'Alabanza',
'Misi\u00f3n', 'Vocaci\u00f3n'
]
}
];
var HAND_DRAWN_TREBLE_CLEF_D =
'M 15.2 31.2 C 13.2 31.2 12.2 29.4 13.4 27.9 C 14.9 26.2 17.9 27.6 17.9 30.8 C 17.9 34.3 14.4 36.2 11.4 34.4 C 8.4 32.5 8.2 27.6 11.4 24.4 C 14.2 21.6 17.5 18.2 17.5 11.8 C 17.5 7.4 15.8 5.2 14.3 5.2 C 12.7 5.2 11.8 8.2 12.4 13.5 L 15.2 44.5 C 15.5 48.2 13.4 50.2 10.9 49.4 C 9.4 48.9 8.9 47.1 10.1 46.1 C 11.1 45.3 12.5 46.1 12.4 47.4';
function escHtml(s) {
return String(s == null ? '' : s)
.replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;').replace(/"/g, '&quot;');
}
function normSearch(s) {
var txt = String(s || '').toLowerCase();
if (typeof txt.normalize === 'function') {
txt = txt.normalize('NFD').replace(/[\u0300-\u036f]/g, '');
}
return txt.replace(/[^a-z0-9\s:]/g, ' ').replace(/\s+/g, ' ').trim();
}
function heartSvg(filled, cls) {
return '<svg class="' + (cls || 'hm-heart-ico') + (filled ? ' is-filled' : '') + '" viewBox="0 0 24 24" aria-hidden="true" focusable="false">' +
'<path d="M12 21.35l-1.45-1.32C5.4 15.36 2 12.28 2 8.5 2 5.42 4.42 3 7.5 3c1.74 0 3.41.81 4.5 2.09C13.09 3.81 14.76 3 16.5 3 19.58 3 22 5.42 22 8.5c0 3.78-3.4 6.86-8.55 11.54L12 21.35z" ' +
(filled ? 'fill="currentColor" stroke="currentColor" stroke-width="1.2"' : 'fill="none" stroke="currentColor" stroke-width="2"') +
' stroke-linejoin="round"/></svg>';
}
function normCatKey(s) {
var txt = String(s || '').toLowerCase();
if (typeof txt.normalize === 'function') {
txt = txt.normalize('NFD').replace(/[\u0300-\u036f]/g, '');
}
return txt.replace(/[^a-z0-9]+/g, ' ').trim();
}
var HM_ROLE_PREFIX_RE = /^(?:\u00a9\s*(?:\d{4}\s*)?|trad\.\s*(?:al\s+)?(?:(?:espa[n\u00f1]ol|alem[a\u00e1]n|ingl[e\u00e9]s|portugu[e\u00e9]s|lat[i\u00ed]n|franc[e\u00e9]s|sueco|dan[e\u00e9]s|noruego|griego|italiano)\s*:?\s*)?|(?:espa[n\u00f1]ol|ingl[e\u00e9]s|alem[a\u00e1]n|lat[i\u00ed]n)\s*:|inspirado\s+por\s+|basado\s+en\s+|seg[u\u00fa]n\s+|(?:adapt|arr|ed|comp|armoniz)\.\s*(?:por\s+)?|armonizaci[o\u00f3]n\s+(?:por\s+|de\s+)?|revisado\s+por\s+|versi[o\u00f3]n\s+de\s+|(?:estribillo|estrofas?)\s*:|estr\.\s*[\d,\-\sy]+:?\s*|y\s+)\s*/i;
var HM_GENERIC_SKIP = {
desconocido: 1, desconocida: 1, anonimo: 1, anonima: 1, tradicional: 1,
aleman: 1, alemana: 1, latin: 1, ingles: 1, inglesa: 1, frances: 1, francesa: 1,
espanol: 1, espanola: 1, sueco: 1, sueca: 1, danes: 1, danesa: 1, noruego: 1, noruega: 1,
irlandes: 1, irlandesa: 1, gales: 1, galesa: 1, escoces: 1, escocesa: 1,
italiano: 1, italiana: 1, hebreo: 1, hebrea: 1, vasco: 1, vasca: 1, griego: 1, griega: 1,
checo: 1, checa: 1, holandes: 1, holandesa: 1, polaco: 1, polaca: 1, austriaco: 1, austriaca: 1,
finlandes: 1, finlandesa: 1, ruso: 1, rusa: 1, suizo: 1, suiza: 1, latinoamericano: 1,
tanzano: 1, gaelica: 1, gaelico: 1, welsh: 1,
'melodia francesa': 1, 'melodia alemana': 1, 'melodia hebrea': 1, 'melodia siciliana': 1,
'melodia inglesa': 1, 'melodia irlandesa': 1, 'melodia tradicional': 1, 'melodia popular': 1,
'canto aleman': 1, 'canto llano': 1, 'canto gregoriano': 1, 'canto popular': 1,
'villancico frances': 1, 'villancico espanol': 1, 'villancico puertorriqueno': 1, 'villancico tradicional': 1,
'espiritual afroamericano': 1, 'aguinaldo puertorriqueno': 1, 'himno latino': 1,
'aleman medieval': 1, 'tradicional de espana': 1, 'latin y aleman': 1, 'cancion italiana': 1,
salmo: 1, biblia: 1, adapt: 1, arr: 1, alt: 1, atrib: 1, estribillo: 1, estrofas: 1, 's f': 1, siglo: 1, c: 1
};
function isSkippableEntity(name) {
if (!name || name.indexOf(':') !== -1) return true;
var nk = normCatKey(name);
if (!nk || nk.length < 3 || HM_GENERIC_SKIP[nk]) return true;
if (/^(?:siglo\s+[ivx]+|c\s*\d|\d|estr\b|parte\b|modo\s+[ivx\d]|salmo\s+\d)/.test(nk)) return true;
if (/^(?:melodia|canto|cancion|villancico|himno|tradicional|folclore|popular|espiritual|aguinaldo|tonada|coro)\b/.test(nk)) return true;
return false;
}
function parseCreditsSpans(creditsStr) {
var raw = String(creditsStr || '');
var spans = [];
if (!raw) return spans;
var secRe = /([^\u00b7]+)/g;
var secM;
while ((secM = secRe.exec(raw)) !== null) {
var secTxt = secM[1];
var secBase = secM.index;
var headM = secTxt.match(/^(\s*)(Letra\s+y\s+M[u\u00fa]sica|Letra|M[u\u00fa]sica)\s*:\s*/i);
if (!headM) continue;
var kind = headM[2].toLowerCase();
var isLetra = kind.indexOf('letra') !== -1;
var isMusica = kind.indexOf('sica') !== -1;
var catType = (isLetra && isMusica) ? 'creator' : (isLetra ? 'author' : 'composer');
var bodyStart = secBase + headM[0].length;
var body = secTxt.slice(headM[0].length);
var clRe = /([^;]+)/g;
var clM;
while ((clM = clRe.exec(body)) !== null) {
var cl = clM[1];
var clBase = bodyStart + clM.index;
var leadM = cl.match(/^\s*/);
var off = leadM ? leadM[0].length : 0;
var s = cl.slice(off);
for (var guard = 0; guard < 6; guard++) {
var pm = s.match(HM_ROLE_PREFIX_RE);
if (!pm || !pm[0].length) break;
off += pm[0].length;
s = s.slice(pm[0].length);
}
var commaIdx = s.indexOf(',');
var rawName = commaIdx !== -1 ? s.slice(0, commaIdx) : s;
var cleanName = rawName.replace(/[\s.;:]+$/, '');
var yrM = cleanName.match(/\s+(?:c\.\s*|n\.\s*|m\.\s*|fl\.\s*)?\d{3,4}(?:\s*[-\u2013]\s*(?:c\.\s*)?\d{2,4})?.*$/);
if (yrM) cleanName = cleanName.slice(0, yrM.index).replace(/\s+$/, '');
if (cleanName && !isSkippableEntity(cleanName)) {
spans.push({
start: clBase + off,
end: clBase + off + cleanName.length,
label: cleanName,
key: normCatKey(cleanName),
type: catType,
isAuthor: isLetra,
isComposer: isMusica
});
}
if (commaIdx !== -1) {
var rest = s.slice(commaIdx);
var restBase = clBase + off + commaIdx;
var subRe = /,\s*(?:(?:ed|arr|adapt|armoniz)\.\s*(?:por\s+)?|inspirado\s+por\s+|basado\s+en\s+|y\s+)([A-Z\u00C0-\u00DE][^,;]+)/g;
var sm;
while ((sm = subRe.exec(rest)) !== null) {
var subRaw = sm[1];
var subName = subRaw.replace(/\s+(?:c\.\s*|n\.\s*|m\.\s*|fl\.\s*)?\d{3,4}.*$/, '').replace(/[\s.;:]+$/, '');
if (subName && !isSkippableEntity(subName) && !/^(?:siglo|estr|alt|atrib|adapt|arr|rev|s\.f)/i.test(subName)) {
var subOffset = sm.index + sm[0].indexOf(subRaw);
spans.push({
start: restBase + subOffset,
end: restBase + subOffset + subName.length,
label: subName,
key: normCatKey(subName),
type: catType,
isAuthor: isLetra,
isComposer: isMusica
});
}
}
}
}
}
spans.sort(function (a, b) { return a.start - b.start; });
return spans;
}
var HM_BIBLE_BOOKS = [
[1,'G\u00e9nesis','AT',['gn','gen','genesis']],[2,'\u00c9xodo','AT',['ex','exo','exodo']],[3,'Lev\u00edtico','AT',['lv','lev','levitico']],
[4,'N\u00fameros','AT',['nm','num','numeros']],[5,'Deuteronomio','AT',['dt','deut','deuteronomio']],[6,'Josu\u00e9','AT',['jos','josue']],
[7,'Jueces','AT',['jue','jueces']],[8,'Rut','AT',['rt','rut']],[9,'1 Samuel','AT',['1 s','1 sam','1 samuel','1s','1sam']],
[10,'2 Samuel','AT',['2 s','2 sam','2 samuel','2s','2sam']],[11,'1 Reyes','AT',['1 r','1 rey','1 reyes','1r']],[12,'2 Reyes','AT',['2 r','2 rey','2 reyes','2r']],
[13,'1 Cr\u00f3nicas','AT',['1 cr','1 cro','1 cron','1 cronicas','1cr']],[14,'2 Cr\u00f3nicas','AT',['2 cr','2 cro','2 cron','2 cronicas','2cr']],[15,'Esdras','AT',['esd','esdras']],
[16,'Nehem\u00edas','AT',['neh','nehemias']],[17,'Ester','AT',['est','ester']],[18,'Job','AT',['job']],
[19,'Salmos','AT',['sal','salmo','salmos']],[20,'Proverbios','AT',['pr','pro','prov','proverbios']],[21,'Eclesiast\u00e9s','AT',['ec','ecl','eclesiastes']],
[22,'Cantares','AT',['cnt','cant','cantares']],[23,'Isa\u00edas','AT',['is','isa','isaias']],[24,'Jerem\u00edas','AT',['jer','jeremias']],
[25,'Lamentaciones','AT',['lm','lam','lamentaciones']],[26,'Ezequiel','AT',['ez','eze','ezeq','ezequiel']],[27,'Daniel','AT',['dn','dan','daniel']],
[28,'Oseas','AT',['os','ose','oseas']],[29,'Joel','AT',['jl','joel']],[30,'Am\u00f3s','AT',['am','amos']],
[31,'Abd\u00edas','AT',['abd','abdias']],[32,'Jon\u00e1s','AT',['jon','jonas']],[33,'Miqueas','AT',['mi','miq','miqueas']],
[34,'Nah\u00fam','AT',['nah','nahum']],[35,'Habacuc','AT',['hab','habacuc']],[36,'Sofon\u00edas','AT',['sof','sofonias']],
[37,'Hageo','AT',['hag','hageo']],[38,'Zacar\u00edas','AT',['zac','zacarias']],[39,'Malaqu\u00edas','AT',['mal','malaquias']],
[40,'Mateo','NT',['mt','mat','mateo']],[41,'Marcos','NT',['mc','mr','mar','marcos']],[42,'Lucas','NT',['lc','luc','lucas']],
[43,'Juan','NT',['jn','juan']],[44,'Hechos','NT',['hch','hech','hechos']],[45,'Romanos','NT',['ro','rom','romanos']],
[46,'1 Corintios','NT',['1 co','1 cor','1 corintios','1co','1cor']],[47,'2 Corintios','NT',['2 co','2 cor','2 corintios','2co','2cor']],[48,'G\u00e1latas','NT',['gl','ga','gal','galatas']],
[49,'Efesios','NT',['ef','efe','efesios']],[50,'Filipenses','NT',['flp','fil','filipenses']],[51,'Colosenses','NT',['col','colosenses']],
[52,'1 Tesalonicenses','NT',['1 ts','1 tes','1 tesalonicenses','1ts','1tes']],[53,'2 Tesalonicenses','NT',['2 ts','2 tes','2 tesalonicenses','2ts','2tes']],[54,'1 Timoteo','NT',['1 ti','1 tim','1 timoteo','1ti','1tim']],
[55,'2 Timoteo','NT',['2 ti','2 tim','2 timoteo','2ti','2tim']],[56,'Tito','NT',['tit','tito']],[57,'Filem\u00f3n','NT',['flm','filemon']],
[58,'Hebreos','NT',['heb','he','hebreos']],[59,'Santiago','NT',['stg','sant','santiago']],[60,'1 Pedro','NT',['1 p','1 pe','1 ped','1 pedro','1p']],
[61,'2 Pedro','NT',['2 p','2 pe','2 ped','2 pedro','2p']],[62,'1 Juan','NT',['1 jn','1 juan','1jn']],[63,'2 Juan','NT',['2 jn','2 juan','2jn']],
[64,'3 Juan','NT',['3 jn','3 juan','3jn']],[65,'Judas','NT',['jud','judas']],[66,'Apocalipsis','NT',['ap','apoc','apocalipsis']]
];
var HM_SINGLE_CH_BOOKS = { 31: 1, 57: 1, 63: 1, 64: 1, 65: 1 };
var HM_BOOK_BY_ID = {};
var HM_BOOK_ALIAS = {};
HM_BIBLE_BOOKS.forEach(function (b) {
var obj = { id: b[0], name: b[1], testament: b[2], key: 'book-' + b[0] };
HM_BOOK_BY_ID[b[0]] = obj;
b[3].forEach(function (al) { HM_BOOK_ALIAS[al] = obj; });
});
var HM_BIBLE_VERSIONS = {
RV1960: { id: 'RV1960', short: 'RV60', label: 'Reina-Valera 1960', bgCode: 'RVR1960' },
LBLA: { id: 'LBLA', short: 'LBLA', label: 'La Biblia de las Am\u00e9ricas', bgCode: 'LBLA' },
NVI: { id: 'NVI', short: 'NVI', label: 'Nueva Versi\u00f3n Internacional', bgCode: 'NVI' },
ESV: { id: 'ESV', short: 'ESV', label: 'English Standard Version', bgCode: 'ESV' }
};
function parseScriptureSlices(bookId, restStr) {
var s = String(restStr || '').trim().replace(/\.+$/, '');
s = s.replace(/[\u2013\u2014]/g, '-');
s = s.replace(/(\d+)\.(\d+)/g, '$1:$2');
s = s.replace(/:\s+/g, ':');
s = s.replace(/(\d+)\s+(\d+:\d+)/g, '$1, $2');
s = s.replace(/(\d+)ss\.?/gi, function (_, n) { return n + '-' + (Number(n) + 8); });
s = s.replace(/(\d)[a-c]\b/gi, '$1');
if (s.charAt(0) === ':') s = '1' + s;
var slices = [];
var curCh = HM_SINGLE_CH_BOOKS[bookId] ? 1 : null;
var parts = s.split(',');
for (var i = 0; i < parts.length; i++) {
var p = parts[i].trim();
if (!p) continue;
var m = /^(\d+):(\d+)-(\d+):(\d+)$/.exec(p);
if (m) {
var c1 = Number(m[1]), v1 = Number(m[2]), c2 = Number(m[3]), v2 = Number(m[4]);
curCh = c2;
for (var ch = c1; ch <= c2; ch++) slices.push({ bookId: bookId, chapter: ch, startVerse: ch === c1 ? v1 : 1, endVerse: ch === c2 ? v2 : 999 });
continue;
}
m = /^(\d+):(\d+)-(\d+)$/.exec(p);
if (m) {
curCh = Number(m[1]);
slices.push({ bookId: bookId, chapter: curCh, startVerse: Number(m[2]), endVerse: Number(m[3]) });
continue;
}
m = /^(\d+):(\d+)$/.exec(p);
if (m) {
curCh = Number(m[1]);
slices.push({ bookId: bookId, chapter: curCh, startVerse: Number(m[2]), endVerse: Number(m[2]) });
continue;
}
m = /^(\d+)-(\d+)$/.exec(p);
if (m) {
var a = Number(m[1]), b = Number(m[2]);
if (curCh != null) slices.push({ bookId: bookId, chapter: curCh, startVerse: a, endVerse: b });
else for (var ch2 = a; ch2 <= b; ch2++) slices.push({ bookId: bookId, chapter: ch2, startVerse: 1, endVerse: 999 });
continue;
}
m = /^(\d+)$/.exec(p);
if (m) {
var n1 = Number(m[1]);
if (curCh != null) slices.push({ bookId: bookId, chapter: curCh, startVerse: n1, endVerse: n1 });
else slices.push({ bookId: bookId, chapter: n1, startVerse: 1, endVerse: 999 });
continue;
}
}
return slices.length ? slices : null;
}
function parseScriptureRefs(scStr) {
var raw = String(scStr || '').trim();
if (!raw) return [];
var segs = raw.split(/;|,\s*(?=(?:[1-3]\s*)?[A-Za-z\u00C0-\u00FF]+\.?\s+[\d:])/);
var refs = [];
var lastBook = null;
for (var i = 0; i < segs.length; i++) {
var p = segs[i].trim();
if (!p) continue;
var bm = /^((?:[1-3]\s*)?[A-Za-z\u00C0-\u00FF]+)\.?\s+(.+)$/.exec(p);
var bookObj = null;
var rest = '';
var isCont = false;
if (bm) {
bookObj = HM_BOOK_ALIAS[normCatKey(bm[1])] || null;
rest = bm[2].trim();
if (bookObj) lastBook = bookObj;
} else if (lastBook && /^\d/.test(p)) {
bookObj = lastBook;
rest = p;
isCont = true;
}
if (!bookObj) continue;
var slices = parseScriptureSlices(bookObj.id, rest);
if (!slices) continue;
var first = slices[0];
var resolvedRef = bookObj.name + ' ' + rest.replace(/\.+$/, '');
refs.push({
display: p,
resolvedRef: resolvedRef,
bookId: bookObj.id,
bookKey: bookObj.key,
bookName: bookObj.name,
isCont: isCont,
slices: slices,
sortNum: first.chapter * 1000 + first.startVerse
});
}
return refs;
}
var hmBollsChapterCache = {};
var hmBibleMemCache = {};
var HM_BIBLE_LS_KEY = 'hm_bible_cache_v1';
function getHmBibleCached(cacheKey) {
if (hmBibleMemCache[cacheKey]) return hmBibleMemCache[cacheKey];
try {
var raw = localStorage.getItem(HM_BIBLE_LS_KEY);
if (!raw) return null;
var map = JSON.parse(raw);
if (map && map[cacheKey]) { hmBibleMemCache[cacheKey] = map[cacheKey]; return map[cacheKey]; }
} catch (_) {}
return null;
}
function setHmBibleCached(cacheKey, html) {
hmBibleMemCache[cacheKey] = html;
try {
var raw = localStorage.getItem(HM_BIBLE_LS_KEY);
var map = raw ? JSON.parse(raw) : {};
map[cacheKey] = html;
var ks = Object.keys(map);
if (ks.length > 80) {
for (var i = 0; i < ks.length - 80; i++) delete map[ks[i]];
}
localStorage.setItem(HM_BIBLE_LS_KEY, JSON.stringify(map));
} catch (_) {}
}
function fetchHmBollsChapter(verId, bookId, chapter) {
var ck = verId + ':' + bookId + ':' + chapter;
if (hmBollsChapterCache[ck]) return hmBollsChapterCache[ck];
var url = 'https://bolls.life/get-chapter/' + encodeURIComponent(verId) + '/' + bookId + '/' + chapter + '/';
var ctrl = typeof AbortController !== 'undefined' ? new AbortController() : null;
var timer = ctrl ? setTimeout(function () { ctrl.abort(); }, 10000) : null;
var p = fetch(url, ctrl ? { signal: ctrl.signal } : undefined)
.then(function (r) { if (!r.ok) throw new Error('HTTP ' + r.status); return r.json(); })
.finally(function () { if (timer) clearTimeout(timer); });
hmBollsChapterCache[ck] = p;
return p.catch(function (err) { delete hmBollsChapterCache[ck]; throw err; });
}
function cleanBollsVerseText(str) {
return String(str || '')
.replace(/<S>\d+<\/S>/gi, '')
.replace(/<br\s*\/?>/gi, ' ')
.replace(/<[^>]+>/g, '')
.replace(/\s+/g, ' ')
.trim();
}
function fetchHmBiblePassage(resolvedRef, slices, verId) {
var v = HM_BIBLE_VERSIONS[verId] ? verId : 'RV1960';
var ck = v + '|' + resolvedRef;
var hit = getHmBibleCached(ck);
if (hit) return Promise.resolve(hit);
if (!slices || !slices.length) return Promise.reject(new Error('Referencia no v\u00e1lida'));
var uniqChapters = [];
var seenCh = {};
slices.forEach(function (sl) {
var k = sl.bookId + ':' + sl.chapter;
if (!seenCh[k]) { seenCh[k] = 1; uniqChapters.push({ bookId: sl.bookId, chapter: sl.chapter }); }
});
return Promise.all(uniqChapters.map(function (c) {
return fetchHmBollsChapter(v, c.bookId, c.chapter).then(function (rows) { return { key: c.bookId + ':' + c.chapter, rows: rows }; });
})).then(function (fetched) {
var byKey = {};
fetched.forEach(function (f) { byKey[f.key] = Array.isArray(f.rows) ? f.rows : []; });
var multiCh = uniqChapters.length > 1;
var blocks = [];
slices.forEach(function (sl) {
var rows = byKey[sl.bookId + ':' + sl.chapter] || [];
var segs = [];
for (var i = 0; i < rows.length; i++) {
var row = rows[i];
if (!row || row.verse < sl.startVerse || row.verse > sl.endVerse) continue;
var txt = cleanBollsVerseText(row.text);
if (txt) segs.push('<sup>' + row.verse + '</sup>' + escHtml(txt));
}
if (segs.length) {
if (multiCh) blocks.push('<div class="hm-bible-ch-tag">Cap\u00edtulo ' + sl.chapter + '</div>');
blocks.push('<p>' + segs.join(' ') + '</p>');
}
});
if (!blocks.length) throw new Error('Pasaje no disponible en esta versi\u00f3n');
var html = blocks.join('');
setHmBibleCached(ck, html);
return html;
});
}
function computeEaster(year) {
var a = year % 19;
var b = Math.floor(year / 100);
var c = year % 100;
var d = Math.floor(b / 4);
var e = b % 4;
var f = Math.floor((b + 8) / 25);
var g = Math.floor((b - f + 1) / 3);
var h = (19 * a + b - d - g + 15) % 30;
var i = Math.floor(c / 4);
var k = c % 4;
var l = (32 + 2 * e + 2 * i - h - k) % 7;
var m = Math.floor((a + 11 * h + 22 * l) / 451);
var month = Math.floor((h + l - 7 * m + 114) / 31);
var day = ((h + l - 7 * m + 114) % 31) + 1;
return new Date(year, month - 1, day);
}
function addDays(dateObj, n) {
return new Date(dateObj.getFullYear(), dateObj.getMonth(), dateObj.getDate() + n);
}
function diffDays(a, b) {
var utcA = Date.UTC(a.getFullYear(), a.getMonth(), a.getDate());
var utcB = Date.UTC(b.getFullYear(), b.getMonth(), b.getDate());
return Math.round((utcA - utcB) / 86400000);
}
function getAdvent1(year) {
var stAndrew = new Date(year, 10, 30);
var dow = stAndrew.getDay();
var delta = dow <= 3 ? -dow : 7 - dow;
return addDays(stAndrew, delta);
}
function resolveLiturgicalDay(dateObj, adventColor) {
var d = dateObj || new Date();
var yr = d.getFullYear();
var month = d.getMonth() + 1;
var day = d.getDate();
var sun = d.getDay() === 0 ? d : addDays(d, 7 - d.getDay());
var sYr = sun.getFullYear();
var adv1 = getAdvent1(sYr);
var prevAdv1 = getAdvent1(sYr - 1);
var christmas = new Date(sYr, 11, 25);
var easter = computeEaster(sYr);
var ashWed = addDays(easter, -46);
var palmSun = addDays(easter, -7);
var pentecost = addDays(easter, 49);
var trinity = addDays(easter, 56);
var dFromEaster = diffDays(sun, easter);
if (month === 10 && day >= 25 && d.getDay() === 0) {
return { dayKey: 'reforma', season: 'Reforma', label: 'D\u00eda de la Reforma', color: '#9b1c31', sectionHint: 'Reforma' };
}
if (sun >= adv1 && sun < christmas) {
var wAdv = Math.min(4, Math.floor(diffDays(sun, adv1) / 7) + 1);
return {
dayKey: 'adv-' + wAdv,
season: 'Tiempo de Adviento',
label: wAdv + '\u00ba Domingo de Adviento',
color: adventColor === 'blue' ? '#1e3a8a' : '#6f1f62',
sectionHint: 'Adviento',
isAdvent: true
};
}
var jan6 = new Date(sYr, 0, 6);
if ((month === 12 && day >= 25) || (month === 1 && day <= 5)) {
var navN = (month === 12) ? 'nav-1' : 'nav-2';
if (month === 12 && day === 25) navN = 'nav-dia';
return {
dayKey: navN, season: 'Tiempo de Navidad', label: month === 12 && day === 25 ? 'Natividad de Nuestro Se\u00f1or' : 'Tiempo de Navidad',
color: '#946716', sectionHint: 'Navidad'
};
}
if (d >= prevAdv1 && d < new Date(yr, 11, 25) && month === 12) {
var wAdv2 = Math.min(4, Math.floor(diffDays(d, prevAdv1) / 7) + 1);
return {
dayKey: 'adv-' + wAdv2, season: 'Tiempo de Adviento', label: wAdv2 + '\u00ba Domingo de Adviento',
color: adventColor === 'blue' ? '#1e3a8a' : '#6f1f62', sectionHint: 'Adviento', isAdvent: true
};
}
if (sun >= jan6 && sun < ashWed) {
var epiW = Math.floor(diffDays(sun, jan6) / 7) + 1;
if (dFromEaster === -70) return { dayKey: 'transfig', season: 'Epifan\u00eda', label: 'Transfiguraci\u00f3n de Nuestro Se\u00f1or', color: '#946716', sectionHint: 'Epifan\u00eda' };
if (dFromEaster === -63) return { dayKey: 'septuagesima', season: 'Pre-Cuaresma', label: 'Septuag\u00e9sima', color: '#286e33', sectionHint: 'Cuaresma' };
if (dFromEaster === -56) return { dayKey: 'sexagesima', season: 'Pre-Cuaresma', label: 'Sexag\u00e9sima', color: '#286e33', sectionHint: 'Cuaresma' };
if (dFromEaster === -49) return { dayKey: 'quincuagesima', season: 'Pre-Cuaresma', label: 'Quincuag\u00e9sima', color: '#286e33', sectionHint: 'Cuaresma' };
return {
dayKey: 'epi-' + Math.min(5, Math.max(1, epiW)),
season: 'Tiempo de Epifan\u00eda',
label: Math.min(5, Math.max(1, epiW)) + '\u00ba Domingo despu\u00e9s de Epifan\u00eda',
color: '#286e33',
sectionHint: 'Epifan\u00eda'
};
}
if (d >= ashWed && d < palmSun) {
var lentW = Math.max(1, Math.min(5, Math.floor(diffDays(sun, ashWed) / 7) + 1));
return {
dayKey: 'cua-' + lentW, season: 'Tiempo de Cuaresma',
label: lentW + '\u00ba Domingo de Cuaresma', color: '#5b21b6', sectionHint: 'Cuaresma'
};
}
if (d >= palmSun && d < easter) {
return { dayKey: 'ramos', season: 'Semana Santa', label: 'Semana Santa / Domingo de Ramos', color: '#9b1c31', sectionHint: 'Semana Santa' };
}
if (d >= easter && d < pentecost) {
var eW = Math.max(1, Math.min(7, Math.floor(diffDays(sun, easter) / 7) + 1));
return {
dayKey: eW === 1 ? 'pas-1' : ('pas-' + eW),
season: 'Tiempo de Pascua',
label: eW === 1 ? 'Resurrecci\u00f3n de Nuestro Se\u00f1or' : (eW + '\u00ba Domingo de Pascua'),
color: '#946716', sectionHint: 'Pascua'
};
}
if (sun.getTime() === pentecost.getTime()) {
return { dayKey: 'pentecostes', season: 'Pentecost\u00e9s', label: 'D\u00eda de Pentecost\u00e9s', color: '#9b1c31', sectionHint: 'Pentecost\u00e9s' };
}
if (sun.getTime() === trinity.getTime()) {
return { dayKey: 'trinidad', season: 'Sant\u00edsima Trinidad', label: 'Sant\u00edsima Trinidad', color: '#946716', sectionHint: 'Sant\u00edsima Trinidad' };
}
var trinW = Math.max(1, Math.min(26, Math.floor(diffDays(sun, trinity) / 7)));
if (sun >= addDays(getAdvent1(sYr), -7)) {
return { dayKey: 'ultimo', season: 'Fin del A\u00f1o Eclesi\u00e1stico', label: '\u00daltimo Domingo del A\u00f1o Eclesi\u00e1stico', color: '#286e33', sectionHint: 'Segunda Venida' };
}
return {
dayKey: 'trin-' + trinW, season: 'Tiempo de la Iglesia',
label: trinW + '\u00ba Domingo despu\u00e9s de Trinidad', color: '#286e33', sectionHint: 'Iglesia'
};
}
function decodeGzipBase64Json(b64) {
if (!b64) return Promise.resolve(null);
if (typeof DecompressionStream === 'undefined') return Promise.resolve(null);
var bin = atob(b64);
var bytes = new Uint8Array(bin.length);
for (var i = 0; i < bin.length; i++) bytes[i] = bin.charCodeAt(i);
var ds = new DecompressionStream('gzip');
var stream = new Blob([bytes]).stream().pipeThrough(ds);
return new Response(stream).text().then(function (t) { return JSON.parse(t); });
}
function loadPrefs() {
try {
var raw = localStorage.getItem(PREF_KEY);
return raw ? JSON.parse(raw) : {};
} catch (_) {
return {};
}
}
function savePrefs(obj) {
try {
localStorage.setItem(PREF_KEY, JSON.stringify(obj));
} catch (_) {}
}
function ensureVerovioLoaded() {
var shared = window.__LSB_VEROVIO_SHARED__ || (window.__LSB_VEROVIO_SHARED__ = { tk: null, promise: null });
if (shared.tk) return Promise.resolve(shared.tk);
if (shared.promise) return shared.promise;
shared.promise = new Promise(function (resolve, reject) {
var settled = false;
function tryReadyToolkit() {
try {
if (window.verovio && window.verovio.toolkit) {
var candidate = new window.verovio.toolkit();
if (typeof candidate.getVersion === 'function' && candidate.getVersion()) {
return candidate;
}
}
} catch (_) {}
return null;
}
function finishResolve(tk) {
if (settled) return;
settled = true;
shared.tk = tk;
resolve(tk);
}
function finishReject(err) {
if (settled) return;
settled = true;
shared.promise = null;
reject(err);
}
function waitForRuntime() {
var readyTk = tryReadyToolkit();
if (readyTk) { finishResolve(readyTk); return; }
var mod = window.verovio && window.verovio.module;
if (mod) {
var prevCb = mod.onRuntimeInitialized;
mod.onRuntimeInitialized = function () {
if (typeof prevCb === 'function') { try { prevCb(); } catch (_) {} }
var tkNow = tryReadyToolkit();
if (tkNow) finishResolve(tkNow);
else finishReject(new Error('Verovio WASM no respondi\u00f3'));
};
}
var tries = 0;
var poll = setInterval(function () {
if (settled) { clearInterval(poll); return; }
var tkPoll = tryReadyToolkit();
if (tkPoll) { clearInterval(poll); finishResolve(tkPoll); return; }
if (++tries > 240) { clearInterval(poll); finishReject(new Error('Verovio WASM timeout')); }
}, 65);
}
var immediateTk = tryReadyToolkit();
if (immediateTk) { finishResolve(immediateTk); return; }
var existing = document.querySelector('script[data-hm-verovio="1"], script[data-od-verovio="1"]');
if (existing) {
if (window.verovio) waitForRuntime();
else {
existing.addEventListener('load', waitForRuntime);
existing.addEventListener('error', function () { finishReject(new Error('No se pudo cargar Verovio')); });
}
return;
}
var sc = document.createElement('script');
sc.src = VEROVIO_URL;
sc.async = true;
sc.setAttribute('data-hm-verovio', '1');
sc.onload = waitForRuntime;
sc.onerror = function () { finishReject(new Error('No se pudo cargar Verovio')); };
document.head.appendChild(sc);
});
return shared.promise;
}
function bootHimnario() {
var root = document.getElementById('himnario-app');
if (!root || root.getAttribute('data-hm-init') === '1') return;
root.setAttribute('data-hm-init', '1');
var audio = window.__HM_AUDIO__;
var coach = window.__HM_COACH__;
var baseUrl = (root.getAttribute('data-base-url') || '').replace(/\/+$/, '');
var saved = loadPrefs();
var appState = {
view: 'catalog',       
indexMap: null,
allKeys: [],
hodMap: null,
hymnCache: new Map(),
query: '',
listMode: 'all',       
activeSuperGroup: 'all',
activeSection: 'ALL',
activeCategory: null,
catDirMode: null,
catDirSort: 'count',
catDirSharedOnly: false,
catDirLutheran: 'all',
hymnLutheran: 'all',
catIndex: null,
aboutRepo: { hymns: null, tunes: null, authors: null },
bibleVersion: (saved.bibleVersion && HM_BIBLE_VERSIONS[saved.bibleVersion]) ? saved.bibleVersion : 'RV1960',
openSingBible: null,
openCardBible: null,
catalogLimit: 48,
favorites: Array.isArray(saved.favorites) ? saved.favorites.map(String) : [],
recents: Array.isArray(saved.recents) ? saved.recents.map(String) : [],
playlist: Array.isArray(saved.playlist) ? saved.playlist.map(String) : [],
playlistMode: saved.playlistMode === 'step' ? 'step' : 'continuous',
plActive: false,
plIdx: -1,
plAwaitNext: false,
plTimer: null,
plToken: 0,
followMuted: false,
bpmByHymn: saved.bpmByHymn || {},
transposeByHymn: saved.transposeByHymn || {},
vocalRange: saved.vocalRange || null,
theme: saved.theme || 'light',
fontScale: Number(saved.fontScale) || 1.0,
largeMode: Boolean(saved.largeMode),
adventColor: (window.__lsbAdventColor === 'blue' || saved.adventColor === 'blue') ? 'blue' : 'purple',
timbre: 'piano',
melodyLevel: saved.melodyLevel != null ? Number(saved.melodyLevel) : 1.0,
accompLevel: saved.accompLevel != null ? Number(saved.accompLevel) : 1.0,
melodyFade: Boolean(saved.melodyFade),
countInEnabled: saved.countInEnabled !== undefined ? Boolean(saved.countInEnabled) : false,
includeChords: true,
loopPhrase: false,
tempoRamp: false,
tempoRampPass: 0,      
studioOpen: false,
dockMinimized: false,
appInView: true,
pitchRibbonOpen: false,
echoMode: false,
echoPhase: 'idle',     
echoSummary: '',
waitMode: false,
waitHoldMs: 0,
waitHoldLastTs: 0,
hymnKey: '371',
activeHymnDef: null,
stanzaIdx: 0,
phraseIdx: 0,
compiled: null,
queuedNext: null,
phraseTransitions: [],
isHolding: false,
isAutoPlaying: false,
isCountingIn: false,
isLoadingSamples: false,
launchToken: 0,
cancelCountIn: null,
activePointerId: null,
pressOriginY: null,
manualAftertouchOffset: 0,
spaceHeld: false,
lastNoteAttackAudioTime: 0,
lastStruckNoteDurSec: 0.4,
cursorPulse: 0,
anchorAudioTime: 0,
anchorPulse: 0,
nextNotePtr: 0,
nextHarmPtr: 0,
nextAccompPtr: 0,
activeNoteIdx: -1,
activeHarmIdx: -1,
activeSylIdx: -1,
lastSATB: null,
rafId: null,
tickIntervalId: null,
cueTimer: null,
wakeLockSentinel: null
};
var verovioTk = null;
var phraseSvgCache = new Map();
var prewarmedStanzas = new Set();
var pendingNoteTimers = [];
var activePhraseDom = {
noteEls: [], harmEls: [], ballCoords: [],
ballOrb: null, ballAura: null, ballShadow: null, sylEls: []
};
function persist() {
savePrefs({
favorites: appState.favorites,
recents: appState.recents,
playlist: appState.playlist,
playlistMode: appState.playlistMode,
bpmByHymn: appState.bpmByHymn,
transposeByHymn: appState.transposeByHymn,
vocalRange: appState.vocalRange,
theme: appState.theme,
fontScale: appState.fontScale,
largeMode: appState.largeMode,
adventColor: appState.adventColor,
timbre: appState.timbre,
melodyLevel: appState.melodyLevel,
accompLevel: appState.accompLevel,
melodyFade: appState.melodyFade,
countInEnabled: appState.countInEnabled,
bibleVersion: appState.bibleVersion
});
}
var _cachedDayKey = '';
var _cachedDayVal = null;
function getLiturgicalDayCached(adventColor) {
var d = new Date();
var k = d.getFullYear() + '-' + d.getMonth() + '-' + d.getDate() + '|' + (adventColor || 'purple');
if (_cachedDayKey !== k || !_cachedDayVal) {
_cachedDayKey = k;
_cachedDayVal = resolveLiturgicalDay(d, adventColor);
}
return _cachedDayVal;
}
function applyThemeAndScale() {
root.setAttribute('data-edition', 'hl');
root.setAttribute('data-theme', appState.theme);
root.style.setProperty('--hm-font-scale', appState.fontScale.toFixed(2));
root.setAttribute('data-large-mode', appState.largeMode ? '1' : '0');
var dayInfo = getLiturgicalDayCached(appState.adventColor);
root.style.setProperty('--hm-season', dayInfo.color);
if (window.__CANTATA_SALTERIO__ && typeof window.__CANTATA_SALTERIO__.syncHostTheme === 'function') {
  window.__CANTATA_SALTERIO__.syncHostTheme(appState.theme, appState.fontScale, appState.largeMode);
}
}
root.innerHTML =
'<div class="hm-topbar">' +
'<div class="hm-nav-tabs">' +
'<button type="button" class="hm-tab-btn is-active" id="hmTabCatalog">\u00cdndice General <span class="hm-badge-count" id="hmTotalBadge">670</span></button>' +
'<button type="button" class="hm-tab-btn" id="hmTabSing">Cantoral <span class="hm-badge-count" id="hmCurBadge">371</span></button>' +
'<button type="button" class="hm-tab-btn" id="hmTabSalterio">Salterio <span class="hm-badge-count" id="hmSlBadge">150</span></button>' +
'<button type="button" class="hm-tab-btn" id="hmTabPlaylist">Mi Lista <span class="hm-badge-count" id="hmPlBadge">0</span></button>' +
'</div>' +
'<div class="hm-util-bar">' +
'<button type="button" class="hm-icon-btn" id="hmBtnFontDown" title="Reducir texto">A\u2212</button>' +
'<button type="button" class="hm-icon-btn" id="hmBtnFontUp" title="Aumentar texto">A+</button>' +
'<button type="button" class="hm-icon-btn" id="hmBtnLargeMode" title="Modo Lectura Grande / Proyecci\u00f3n">Grande</button>' +
'<button type="button" class="hm-icon-btn" id="hmBtnTheme" title="Cambiar tema">Claro</button>' +
'</div>' +
'</div>' +
'<div class="hm-search-wrap" id="hmSearchBar">' +
'<span class="hm-search-icon" aria-hidden="true">\u2315</span>' +
'<input type="search" class="hm-search-input" id="hmSearchInput" value="" autocomplete="off" placeholder="Buscar por n\u00famero (371\u20131040), t\u00edtulo, letra, melod\u00eda, autor o compositor\u2026">' +
'<button type="button" class="hm-search-clear" id="hmSearchClear" aria-label="Limpiar b\u00fasqueda" hidden>\u2715</button>' +
'<div class="hm-search-pop" id="hmSearchPop" role="listbox" aria-label="Resultados r\u00e1pidos de b\u00fasqueda" hidden></div>' +
'</div>' +
'<div id="hmViewCatalog"></div>' +
'<div id="hmViewSing" hidden></div>' +
'<div id="hmViewSalterio" hidden><div id="salterio-app"' + (baseUrl ? (' data-base-url="' + escHtml(baseUrl) + '"') : '') + '></div></div>' +
'<div id="hmViewPlaylist" hidden></div>' +
'<aside class="hm-dock" id="hmDock" aria-label="Reproductor Karaoke de Himnos">' +
'<div class="hm-dock-top">' +
'<div class="hm-dock-status">' +
'<span id="hmDockLabel">Himno 371 \u00b7 Estrofa 1</span>' +
'<span class="hm-phrase-pill" id="hmPhrasePill">Frase 1</span>' +
'<span class="hm-sample-pill" id="hmSamplePill" hidden>Cargando piano\u2026</span>' +
'</div>' +
'<div class="hm-dock-top-right">' +
'<div class="hm-verse-bar" id="hmVerseChips"></div>' +
'<button type="button" class="hm-action-chip" id="hmBtnNextHymn" title="Ir al siguiente himno de la lista" hidden>Siguiente himno \u203a</button>' +
'<button type="button" class="hm-action-chip" id="hmBtnStudio" title="Afinaci\u00f3n, transposici\u00f3n, \u00f3rgano y pr\u00e1ctica vocal">Estudio y Voz</button>' +
'<button type="button" class="hm-action-chip" id="hmBtnMinimize" title="Minimizar o mostrar reproductor">\u25be</button>' +
'</div>' +
'</div>' +
'<div class="hm-dock-body">' +
'<div class="hm-score-stage"><div class="hm-score-slot" id="hmScoreSlot"><span>Cargando partitura\u2026</span></div></div>' +
'<div class="hm-pitch-ribbon-wrap" id="hmPitchWrap" hidden>' +
'<canvas class="hm-pitch-canvas" id="hmPitchCanvas"></canvas>' +
'<div class="hm-pitch-hud"><span id="hmPitchStatus">Gu\u00eda visual de tono</span><button type="button" class="hm-mini-btn" id="hmBtnToggleMic">Activar micr\u00f3fono</button></div>' +
'</div>' +
'<div class="hm-controls-grid">' +
'<div class="hm-tempo-box">' +
'<div class="hm-tempo-head"><span>Tempo <span class="hm-tempo-bpm" id="hmTempoBpm">\u266a = 100</span></span><span class="hm-tempo-word" id="hmTempoWord">Moderato</span></div>' +
'<div class="hm-slider-row">' +
'<button type="button" class="hm-step-btn" id="hmTempoDown" aria-label="Reducir tempo">\u2212</button>' +
'<input type="range" class="hm-tempo-slider" id="hmTempoSlider" min="52" max="152" step="2" value="100" aria-label="Tempo">' +
'<button type="button" class="hm-step-btn" id="hmTempoUp" aria-label="Aumentar tempo">+</button>' +
'</div>' +
'</div>' +
'<div class="hm-orb-wrap">' +
'<div class="hm-orb-row">' +
'<button type="button" class="hm-orb" id="hmHoldBtn" aria-label="Mantener presionado para cantar y tocar la frase">' +
'<span class="hm-orb-wave hm-orb-wave-1" aria-hidden="true"></span>' +
'<span class="hm-orb-wave hm-orb-wave-2" aria-hidden="true"></span>' +
'<span class="hm-orb-wave hm-orb-wave-3" aria-hidden="true"></span>' +
'<span class="hm-orb-bloom" aria-hidden="true"></span>' +
'<svg class="hm-orb-ring-svg" viewBox="0 0 100 100" aria-hidden="true"><circle class="hm-orb-track" cx="50" cy="50" r="45" fill="none"/><circle class="hm-orb-prog-arc" id="hmOrbArc" cx="50" cy="50" r="45" fill="none" stroke-dasharray="282.74" stroke-dashoffset="282.74"/></svg>' +
'<span class="hm-orb-core" aria-hidden="true"><svg class="hm-orb-pleats" viewBox="0 0 64 64"><circle class="hm-orb-pleat" cx="32" cy="32" r="22" fill="none"/><path class="hm-orb-rosette" d="M32 10 L35.2 28.8 L54 32 L35.2 35.2 L32 54 L28.8 35.2 L10 32 L28.8 28.8 Z" fill="none"/><rect class="hm-orb-rosette" x="23" y="23" width="18" height="18" transform="rotate(45 32 32)" fill="none"/><circle class="hm-orb-pleat hm-orb-pleat-1" cx="32" cy="32" r="13.5" fill="none"/><circle class="hm-orb-nucleus" cx="32" cy="32" r="4.2"/></svg></span>' +
'</button>' +
'<button type="button" class="hm-autoplay-btn" id="hmAutoPlayBtn" aria-pressed="false" title="Reproducci\u00f3n continua"><svg class="hm-ap-icon hm-ap-play" viewBox="0 0 24 24"><path d="M8 5.5v13l11-6.5z" fill="currentColor"/></svg><svg class="hm-ap-icon hm-ap-pause" viewBox="0 0 24 24"><rect x="6.5" y="5.5" width="4" height="13" rx="1.2" fill="currentColor"/><rect x="13.5" y="5.5" width="4" height="13" rx="1.2" fill="currentColor"/></svg></button>' +
'</div>' +
'<span class="hm-orb-caption" id="hmOrbCaption">Mantener \u00b7 Espacio \u00b7 o \u25b6</span>' +
'</div>' +
'<div class="hm-right-tools">' +
'<button type="button" class="hm-action-chip" id="hmPrevPhrase">\u2039 Frase</button>' +
'<button type="button" class="hm-action-chip" id="hmNextPhrase">Frase \u203a</button>' +
'<button type="button" class="hm-action-chip" id="hmBtnLoop" title="Repetir frase en bucle">Repetir</button>' +
'<button type="button" class="hm-action-chip is-active" id="hmBtnChords">Acordes</button>' +
'<button type="button" class="hm-action-chip" id="hmBtnRestart" title="Reiniciar estrofa">\u21ba</button>' +
'</div>' +
'</div>' +
'<div class="hm-studio-drawer" id="hmStudioDrawer" hidden>' +
'<div class="hm-studio-row">' +
'<div class="hm-studio-group"><span>Tono:</span><button type="button" class="hm-mini-btn" id="hmTransDown">\u22121</button><b id="hmTransVal">0 st</b><button type="button" class="hm-mini-btn" id="hmTransUp">+1</button><button type="button" class="hm-mini-btn" id="hmTransReset">0</button></div>' +
'<div class="hm-studio-group"><span>Melod\u00eda:</span><input type="range" class="hm-mini-slider" id="hmMelSlider" min="0" max="100" value="100" aria-label="Volumen melod\u00eda"><span>Acomp:</span><input type="range" class="hm-mini-slider" id="hmAccSlider" min="0" max="100" value="100" aria-label="Volumen acompa\u00f1amiento"></div>' +
'<button type="button" class="hm-action-chip" id="hmBtnFade">Desvanecer gu\u00eda</button>' +
'<button type="button" class="hm-action-chip" id="hmBtnCountIn">Intro / Respira</button>' +
'<button type="button" class="hm-action-chip" id="hmBtnRamp">Subir tempo 80\u2192100%</button>' +
'</div>' +
'<div class="hm-studio-row">' +
'<button type="button" class="hm-action-chip" id="hmBtnPitchRibbon">Gu\u00eda de tono</button>' +
'<div class="hm-studio-group"><span>Tolerancia:</span><select id="hmTolSel" aria-label="Tolerancia vocal"><option value="easy">F\u00e1cil (\u00b150\u00a2)</option><option value="normal" selected>Normal (\u00b130\u00a2)</option><option value="choir">Coro (\u00b115\u00a2)</option></select></div>' +
'<button type="button" class="hm-action-chip" id="hmBtnEcho">Escucha \u2192 Eco</button>' +
'<button type="button" class="hm-action-chip" id="hmBtnWait">Modo Espera</button>' +
'<button type="button" class="hm-action-chip" id="hmBtnRangeModal">Mi tesitura (30s)</button>' +
'<select id="hmMicSel" hidden aria-label="Seleccionar micr\u00f3fono"></select>' +
'</div>' +
'</div>' +
'</div>' +
'</aside>' +
'<div class="hm-modal-backdrop" id="hmRangeModal" hidden>' +
'<div class="hm-modal" role="dialog" aria-modal="true" aria-label="Encuentra tu tesitura vocal">' +
'<h3>Encuentra tu tesitura c\u00f3moda</h3>' +
'<p style="margin:0 0 8px;font-size:13.5px;color:var(--hm-muted);">Canta brevemente tu nota grave y aguda c\u00f3modas para sugerirte la mejor tonalidad en cada himno (100% en tu navegador).</p>' +
'<div class="hm-range-meter" id="hmRangeReadout">Listo para medir</div>' +
'<div style="display:flex;flex-wrap:wrap;gap:6px;justify-content:center;margin-bottom:10px;">' +
'<button type="button" class="hm-chip" id="hmRangeStepLow">1. Medir nota grave</button>' +
'<button type="button" class="hm-chip" id="hmRangeStepHigh">2. Medir nota aguda</button>' +
'<button type="button" class="hm-chip" id="hmRangeClear">Borrar</button>' +
'</div>' +
'<div style="display:flex;justify-content:flex-end;gap:6px;"><button type="button" class="hm-tab-btn is-active" id="hmRangeClose">Cerrar</button></div>' +
'</div>' +
'</div>';
var _audioWarmedOnGesture = false;
function warmAudioOnFirstGesture() {
if (_audioWarmedOnGesture) return;
var ctx = (audio && typeof audio.unlockAudio === 'function') ? audio.unlockAudio() : null;
if (ctx && ctx.state === 'running') {
_audioWarmedOnGesture = true;
root.removeEventListener('touchstart', warmAudioOnFirstGesture, true);
root.removeEventListener('touchend', warmAudioOnFirstGesture, true);
root.removeEventListener('click', warmAudioOnFirstGesture, true);
root.removeEventListener('keydown', warmAudioOnFirstGesture, true);
}
}
root.addEventListener('touchstart', warmAudioOnFirstGesture, { capture: true, passive: true });
root.addEventListener('touchend', warmAudioOnFirstGesture, { capture: true, passive: true });
root.addEventListener('click', warmAudioOnFirstGesture, { capture: true, passive: true });
root.addEventListener('keydown', warmAudioOnFirstGesture, { capture: true, passive: true });
var els = {
tabCatalog: document.getElementById('hmTabCatalog'),
tabSing: document.getElementById('hmTabSing'),
tabSalterio: document.getElementById('hmTabSalterio'),
tabPlaylist: document.getElementById('hmTabPlaylist'),
totalBadge: document.getElementById('hmTotalBadge'),
curBadge: document.getElementById('hmCurBadge'),
plBadge: document.getElementById('hmPlBadge'),
btnFontDown: document.getElementById('hmBtnFontDown'),
btnFontUp: document.getElementById('hmBtnFontUp'),
btnLargeMode: document.getElementById('hmBtnLargeMode'),
btnTheme: document.getElementById('hmBtnTheme'),
viewCatalog: document.getElementById('hmViewCatalog'),
viewSing: document.getElementById('hmViewSing'),
viewSalterio: document.getElementById('hmViewSalterio'),
viewPlaylist: document.getElementById('hmViewPlaylist'),
searchBar: document.getElementById('hmSearchBar'),
searchInput: document.getElementById('hmSearchInput'),
searchClear: document.getElementById('hmSearchClear'),
searchPop: document.getElementById('hmSearchPop'),
dock: document.getElementById('hmDock'),
dockLabel: document.getElementById('hmDockLabel'),
phrasePill: document.getElementById('hmPhrasePill'),
samplePill: document.getElementById('hmSamplePill'),
verseChips: document.getElementById('hmVerseChips'),
btnNextHymn: document.getElementById('hmBtnNextHymn'),
btnStudio: document.getElementById('hmBtnStudio'),
btnMinimize: document.getElementById('hmBtnMinimize'),
scoreSlot: document.getElementById('hmScoreSlot'),
pitchWrap: document.getElementById('hmPitchWrap'),
pitchCanvas: document.getElementById('hmPitchCanvas'),
pitchStatus: document.getElementById('hmPitchStatus'),
btnToggleMic: document.getElementById('hmBtnToggleMic'),
karaokeLine: document.getElementById('hmKaraokeLine'),
lyricProgFill: document.getElementById('hmLyricProgFill'),
nextLine: document.getElementById('hmNextLine'),
tempoSlider: document.getElementById('hmTempoSlider'),
tempoBpm: document.getElementById('hmTempoBpm'),
tempoWord: document.getElementById('hmTempoWord'),
holdBtn: document.getElementById('hmHoldBtn'),
autoPlayBtn: document.getElementById('hmAutoPlayBtn'),
orbArc: document.getElementById('hmOrbArc'),
orbCaption: document.getElementById('hmOrbCaption'),
btnChords: document.getElementById('hmBtnChords'),
btnLoop: document.getElementById('hmBtnLoop'),
studioDrawer: document.getElementById('hmStudioDrawer'),
transVal: document.getElementById('hmTransVal'),
melSlider: document.getElementById('hmMelSlider'),
accSlider: document.getElementById('hmAccSlider'),
btnFade: document.getElementById('hmBtnFade'),
btnCountIn: document.getElementById('hmBtnCountIn'),
btnRamp: document.getElementById('hmBtnRamp'),
btnPitchRibbon: document.getElementById('hmBtnPitchRibbon'),
tolSel: document.getElementById('hmTolSel'),
btnEcho: document.getElementById('hmBtnEcho'),
btnWait: document.getElementById('hmBtnWait'),
btnRangeModal: document.getElementById('hmBtnRangeModal'),
micSel: document.getElementById('hmMicSel'),
rangeModal: document.getElementById('hmRangeModal'),
rangeReadout: document.getElementById('hmRangeReadout')
};
function syncDockVisibility() {
var show = appState.view === 'sing' && appState.appInView;
els.dock.classList.toggle('is-visible', show);
els.dock.classList.toggle('is-minimized', appState.dockMinimized);
els.btnMinimize.textContent = appState.dockMinimized ? '\u25b4' : '\u25be';
root.classList.toggle('has-dock-pad', show && !appState.dockMinimized);
if (show && !appState.dockMinimized) {
root.style.setProperty('--hm-active-dock-h', (els.dock.offsetHeight || 240) + 'px');
if (activePhraseDom.needsRemount && appState.compiled && verovioTk) {
activePhraseDom.needsRemount = false;
requestAnimationFrame(function () {
if (appState.compiled && verovioTk && !appState.dockMinimized) {
mountPhraseScoreIntoDock(appState.compiled);
}
});
}
} else {
root.style.removeProperty('--hm-active-dock-h');
}
}
if (typeof IntersectionObserver !== 'undefined') {
var obs = new IntersectionObserver(function (entries) {
if (!entries || !entries.length) return;
appState.appInView = entries[0].isIntersecting;
syncDockVisibility();
}, { threshold: 0.02 });
obs.observe(root);
}
function syncEngineAudioSettings() {
if (!audio) return;
audio.setEngineSettings({
timbre: appState.timbre,
melodyLevel: appState.followMuted ? 0 : appState.melodyLevel,
accompLevel: appState.followMuted ? 0 : appState.accompLevel,
melodyFade: appState.melodyFade,
stanzaIdx: appState.stanzaIdx,
echoMute: appState.echoPhase === 'sing'
});
}
function requestWakeLock() {
if (!navigator.wakeLock || appState.wakeLockSentinel) return;
navigator.wakeLock.request('screen').then(function (sent) {
appState.wakeLockSentinel = sent;
sent.addEventListener('release', function () { appState.wakeLockSentinel = null; });
}).catch(function () {});
}
function releaseWakeLock() {
if (appState.wakeLockSentinel) {
try { appState.wakeLockSentinel.release(); } catch (_) {}
appState.wakeLockSentinel = null;
}
}
function buildCategoryIndex() {
var tunes = new Map();
var topics = new Map();
var meters = new Map();
var authors = new Map();
var composers = new Map();
var scripture = new Map();
var byHymn = new Map();
var searchBlobs = new Map();
var sectionCounts = {};
function addToMap(mapRef, key, label, hymnKey) {
if (!key) return;
var entry = mapRef.get(key);
if (!entry) {
entry = { key: key, label: label, searchNorm: normSearch(label), keys: [] };
mapRef.set(key, entry);
}
if (entry.keys.indexOf(hymnKey) === -1) entry.keys.push(hymnKey);
}
appState.allKeys.forEach(function (k) {
var m = appState.indexMap[k] || {};
var h = appState.hymnCache.get(k) || null;
var topicLabel = String((h && h.section) || m.s || '').trim();
var topicKey = normCatKey(topicLabel);
if (topicLabel) {
sectionCounts[topicLabel] = (sectionCounts[topicLabel] || 0) + 1;
addToMap(topics, topicKey, topicLabel, k);
}
var tuneLabel = String((h && h.tune) || m.tn || '').trim();
var tuneKey = normCatKey(tuneLabel);
if (tuneKey) addToMap(tunes, tuneKey, tuneLabel, k);
var meterLabel = String((h && h.meter) || m.m || '').trim();
var meterKey = normCatKey(meterLabel);
if (meterKey) addToMap(meters, meterKey, meterLabel, k);
var creditsStr = String((h && h.credits) || m.cr || '').trim();
var spans = parseCreditsSpans(creditsStr);
var hAuthors = [];
var hComposers = [];
var seenA = {};
var seenC = {};
spans.forEach(function (sp) {
if (sp.isAuthor) {
addToMap(authors, sp.key, sp.label, k);
if (!seenA[sp.key]) { seenA[sp.key] = 1; hAuthors.push({ key: sp.key, label: sp.label, type: sp.type }); }
}
if (sp.isComposer) {
addToMap(composers, sp.key, sp.label, k);
if (!seenC[sp.key]) { seenC[sp.key] = 1; hComposers.push({ key: sp.key, label: sp.label, type: sp.type }); }
}
});
var scStr = String((h && h.scripture) || m.sc || '').trim();
var scRefs = parseScriptureRefs(scStr);
var scBookNames = [];
var seenBook = {};
scRefs.forEach(function (ref) {
if (!seenBook[ref.bookId]) {
seenBook[ref.bookId] = ref.sortNum;
scBookNames.push(ref.bookName);
} else if (ref.sortNum < seenBook[ref.bookId]) {
seenBook[ref.bookId] = ref.sortNum;
}
var bEntry = scripture.get(ref.bookKey);
if (!bEntry) {
var bMeta = HM_BOOK_BY_ID[ref.bookId];
bEntry = {
key: ref.bookKey,
bookId: ref.bookId,
testament: bMeta ? bMeta.testament : 'AT',
label: ref.bookName,
searchNorm: normSearch(ref.bookName),
keys: [],
sortByHymn: {},
sampleRefs: []
};
scripture.set(ref.bookKey, bEntry);
}
if (bEntry.keys.indexOf(k) === -1) bEntry.keys.push(k);
if (bEntry.sortByHymn[k] == null || ref.sortNum < bEntry.sortByHymn[k]) {
bEntry.sortByHymn[k] = ref.sortNum;
}
if (bEntry.sampleRefs.length < 6 && bEntry.sampleRefs.indexOf(ref.resolvedRef) === -1) {
bEntry.sampleRefs.push(ref.resolvedRef);
}
});
byHymn.set(k, {
topicKey: topicKey,
topicLabel: topicLabel,
tuneKey: tuneKey,
tuneLabel: tuneLabel,
meterKey: meterKey,
meterLabel: meterLabel,
credits: creditsStr,
authors: hAuthors,
composers: hComposers,
spans: spans,
scriptureStr: scStr,
scriptureRefs: scRefs
});
searchBlobs.set(k, normSearch(k + ' ' + (m.t || '') + ' ' + (m.fl || '') + ' ' + tuneLabel + ' ' + meterLabel + ' ' + scStr + ' ' + scBookNames.join(' ') + ' ' + topicLabel + ' ' + creditsStr));
});
/* Sort hymns within each Scripture book by canonical chapter:verse order */
var scArr = [];
scripture.forEach(function (bEntry) {
bEntry.keys.sort(function (a, b) {
var sa = bEntry.sortByHymn[a] || 0;
var sb = bEntry.sortByHymn[b] || 0;
if (sa !== sb) return sa - sb;
return Number(a) - Number(b);
});
var refPrev = [];
for (var i = 0; i < bEntry.keys.length && refPrev.length < 5; i++) {
var info = byHymn.get(bEntry.keys[i]);
if (info && info.scriptureRefs) {
for (var j = 0; j < info.scriptureRefs.length; j++) {
if (info.scriptureRefs[j].bookId === bEntry.bookId) {
var lbl = info.scriptureRefs[j].resolvedRef;
if (refPrev.indexOf(lbl) === -1) refPrev.push(lbl);
break;
}
}
}
}
bEntry.preview = refPrev.join(' \u00b7 ') + (bEntry.keys.length > refPrev.length ? ' \u2026' : '');
scArr.push(bEntry);
});
var scByBible = scArr.slice().sort(function (a, b) { return a.bookId - b.bookId; });
var scByCount = scArr.slice().sort(function (a, b) {
if (b.keys.length !== a.keys.length) return b.keys.length - a.keys.length;
return a.bookId - b.bookId;
});
var scByAlpha = scArr.slice().sort(function (a, b) {
return a.label.localeCompare(b.label, 'es', { sensitivity: 'base' });
});
function prepDir(mapRef) {
var arr = [];
var sharedTotal = 0;
mapRef.forEach(function (entry) {
if (entry.keys.length >= 2) sharedTotal++;
var prev = entry.keys.slice(0, 6).map(function (hk) {
var hm = appState.indexMap[hk];
return hm ? (hk + ' ' + hm.t) : hk;
}).join(' \u00b7 ');
if (entry.keys.length > 6) prev += ' \u2026';
entry.preview = prev;
arr.push(entry);
});
var byCount = arr.slice().sort(function (a, b) {
if (b.keys.length !== a.keys.length) return b.keys.length - a.keys.length;
return a.label.localeCompare(b.label, 'es', { sensitivity: 'base' });
});
var byAlpha = arr.slice().sort(function (a, b) {
return a.label.localeCompare(b.label, 'es', { sensitivity: 'base' });
});
return { byCount: byCount, byAlpha: byAlpha, sharedTotal: sharedTotal };
}
appState.catIndex = {
topics: topics,
tunes: tunes,
meters: meters,
authors: authors,
composers: composers,
scripture: scripture,
byHymn: byHymn,
searchBlobs: searchBlobs,
sectionCounts: sectionCounts,
dirs: {
topics: prepDir(topics),
tunes: prepDir(tunes),
meters: prepDir(meters),
authors: prepDir(authors),
composers: prepDir(composers),
scripture: { byBible: scByBible, byCount: scByCount, byAlpha: scByAlpha, sharedTotal: scArr.length }
}
};
}
function getCategoryKeys(type, key) {
if (!appState.catIndex || !key) return [];
if (type === 'topic') {
var tp = appState.catIndex.topics.get(key);
return tp ? tp.keys : [];
}
if (type === 'tune') {
var t = appState.catIndex.tunes.get(key);
return t ? t.keys : [];
}
if (type === 'meter') {
var mt = appState.catIndex.meters.get(key);
return mt ? mt.keys : [];
}
if (type === 'scripture') {
var sb = appState.catIndex.scripture.get(key);
return sb ? sb.keys : [];
}
if (type === 'author') {
var a = appState.catIndex.authors.get(key);
return a ? a.keys : [];
}
if (type === 'composer') {
var c = appState.catIndex.composers.get(key);
return c ? c.keys : [];
}
if (type === 'creator') {
var a2 = appState.catIndex.authors.get(key);
var c2 = appState.catIndex.composers.get(key);
var set = {};
var merged = [];
(a2 ? a2.keys : []).concat(c2 ? c2.keys : []).forEach(function (hk) {
if (!set[hk]) { set[hk] = 1; merged.push(hk); }
});
merged.sort(function (x, y) { return Number(x) - Number(y); });
return merged;
}
return [];
}
function renderClickableScriptureHtml(hymnKey, activeRefIdx, filterBookId) {
var info = appState.catIndex && appState.catIndex.byHymn.get(String(hymnKey));
var refs = info && info.scriptureRefs ? info.scriptureRefs : [];
if (!refs.length) return escHtml((info && info.scriptureStr) || '');
var parts = [];
for (var i = 0; i < refs.length; i++) {
var r = refs[i];
if (filterBookId && r.bookId !== filterBookId) continue;
var isOpen = activeRefIdx === i;
var labelTxt = filterBookId ? r.resolvedRef : r.display;
parts.push(
'<button type="button" class="hm-scripture-link' + (isOpen ? ' is-open' : '') + '" data-sc-hymn="' + escHtml(String(hymnKey)) + '" data-sc-idx="' + i + '" title="Leer ' + escHtml(r.resolvedRef) + ' (' + escHtml((HM_BIBLE_VERSIONS[appState.bibleVersion] || HM_BIBLE_VERSIONS.RV1960).short) + ')">' + escHtml(labelTxt) + '</button>'
);
}
if (!parts.length && filterBookId) return renderClickableScriptureHtml(hymnKey, activeRefIdx, null);
return parts.join('; ');
}
function buildBiblePanelShellHtml(refObj, slotId) {
var ver = HM_BIBLE_VERSIONS[appState.bibleVersion] || HM_BIBLE_VERSIONS.RV1960;
var bookCnt = getCategoryKeys('scripture', refObj.bookKey).length;
var verOpts = Object.keys(HM_BIBLE_VERSIONS).map(function (vid) {
var vo = HM_BIBLE_VERSIONS[vid];
return '<option value="' + vid + '"' + (vid === ver.id ? ' selected' : '') + '>' + escHtml(vo.short) + '</option>';
}).join('');
return '<div class="hm-bible-inline" data-bible-panel="1">' +
'<div class="hm-bible-inline-head">' +
'<div class="hm-bible-inline-title-wrap">' +
'<span class="hm-bible-inline-ref">' + escHtml(refObj.resolvedRef) + '</span>' +
'<span class="hm-bible-inline-ver">' + escHtml(ver.label) + '</span>' +
'</div>' +
'<div class="hm-bible-inline-tools">' +
'<select class="hm-bible-ver-sel" data-bible-ver="1" aria-label="Versi\u00f3n b\u00edblica">' + verOpts + '</select>' +
(bookCnt > 0 ? '<button type="button" class="hm-mini-btn" data-cat-type="scripture" data-cat-key="' + escHtml(refObj.bookKey) + '" data-cat-label="' + escHtml(refObj.bookName) + '">Himnos de ' + escHtml(refObj.bookName) + ' (' + bookCnt + ')</button>' : '') +
'<button type="button" class="hm-mini-btn" data-bible-close="1" title="Cerrar pasaje">\u2715</button>' +
'</div>' +
'</div>' +
'<div class="hm-bible-inline-body" id="' + slotId + '"><div class="hm-bible-loading">Cargando ' + escHtml(refObj.resolvedRef) + ' (' + escHtml(ver.short) + ')\u2026</div></div>' +
'</div>';
}
var _bibleLoadToken = 0;
function loadBibleIntoSlot(slotEl, refObj) {
if (!slotEl || !refObj) return;
var ver = HM_BIBLE_VERSIONS[appState.bibleVersion] || HM_BIBLE_VERSIONS.RV1960;
var tok = ++_bibleLoadToken;
slotEl.setAttribute('data-load-tok', String(tok));
fetchHmBiblePassage(refObj.resolvedRef, refObj.slices, ver.id).then(function (html) {
if (slotEl.getAttribute('data-load-tok') !== String(tok)) return;
slotEl.innerHTML = html;
}).catch(function () {
if (slotEl.getAttribute('data-load-tok') !== String(tok)) return;
var bgUrl = 'https://www.biblegateway.com/passage/?search=' + encodeURIComponent(refObj.resolvedRef) + '&version=' + encodeURIComponent(ver.bgCode);
slotEl.innerHTML = '<div class="hm-bible-err"><span>No se pudo cargar ' + escHtml(refObj.resolvedRef) + ' desde la API.</span><a class="hm-bible-ext" href="' + bgUrl + '" target="_blank" rel="noopener">Abrir en BibleGateway \u2197</a></div>';
});
}
function renderSingBibleInline() {
var host = document.getElementById('hmSingBibleSlot');
if (!host) return;
var cur = appState.openSingBible;
if (!cur || !appState.activeHymnDef || String(appState.activeHymnDef.number || appState.hymnKey) !== String(cur.hymnKey)) {
host.innerHTML = '';
return;
}
var info = appState.catIndex && appState.catIndex.byHymn.get(String(cur.hymnKey));
var refObj = info && info.scriptureRefs && info.scriptureRefs[cur.refIdx];
if (!refObj) { host.innerHTML = ''; return; }
var slotId = 'hmSingBibleBody';
host.innerHTML = buildBiblePanelShellHtml(refObj, slotId);
var bodyEl = document.getElementById(slotId);
loadBibleIntoSlot(bodyEl, refObj);
var footSc = els.viewSing.querySelector('#hmSingScripture');
if (footSc) footSc.innerHTML = renderClickableScriptureHtml(cur.hymnKey, cur.refIdx, null);
var scrollAboveDock = function () {
var rect = host.getBoundingClientRect();
var dockH = (!appState.dockMinimized && els.dock && els.dock.offsetHeight) ? els.dock.offsetHeight : 0;
var availBot = window.innerHeight - dockH - 24;
if (rect.bottom > availBot || rect.top < 24) {
var targetTop = Math.max(0, window.scrollY + rect.bottom - availBot);
window.scrollTo({ top: targetTop, behavior: 'smooth' });
}
};
requestAnimationFrame(scrollAboveDock);
setTimeout(scrollAboveDock, 350);
}
function renderClickableCreditsHtml(hymnKey, creditsStr) {
var raw = String(creditsStr || '');
if (!raw) return '';
var info = appState.catIndex && appState.catIndex.byHymn.get(String(hymnKey));
var spans = (info && info.credits === raw) ? info.spans : parseCreditsSpans(raw);
if (!spans || !spans.length) return escHtml(raw);
var out = '';
var cursor = 0;
spans.forEach(function (sp) {
if (sp.start < cursor || sp.end > raw.length) return;
if (sp.start > cursor) out += escHtml(raw.slice(cursor, sp.start));
var cnt = getCategoryKeys(sp.type, sp.key).length;
var roleLbl = sp.type === 'creator' ? 'autor y compositor' : (sp.type === 'author' ? 'autor' : 'compositor');
var tip = cnt > 1
? ('Ver los ' + cnt + ' himnos de ' + sp.label + ' (' + roleLbl + ')')
: ('Ver categoría de ' + sp.label + ' (' + roleLbl + ')');
out += '<button type="button" class="hm-meta-link" data-cat-type="' + sp.type + '" data-cat-key="' + escHtml(sp.key) + '" data-cat-label="' + escHtml(sp.label) + '" title="' + escHtml(tip) + '">' + escHtml(raw.slice(sp.start, sp.end)) + '</button>';
cursor = sp.end;
});
if (cursor < raw.length) out += escHtml(raw.slice(cursor));
return out;
}
function openCategory(type, key, label) {
if (!type || !key) return;
var cleanLabel = label || key;
if (appState.catIndex) {
var lookupMap = type === 'topic' ? appState.catIndex.topics
: (type === 'tune' ? appState.catIndex.tunes
: (type === 'meter' ? appState.catIndex.meters
: (type === 'scripture' ? appState.catIndex.scripture
: (type === 'composer' ? appState.catIndex.composers : appState.catIndex.authors))));
var found = lookupMap && lookupMap.get(key);
if (found && found.label) cleanLabel = found.label;
else if (type === 'creator') {
var foundC = appState.catIndex.composers.get(key);
if (foundC && foundC.label) cleanLabel = foundC.label;
}
}
appState.activeCategory = { type: type, key: key, label: cleanLabel };
appState.catDirMode = null;
appState.openCardBible = null;
appState.listMode = 'all';
appState.activeSuperGroup = 'all';
appState.activeSection = 'ALL';
appState.query = '';
appState.catalogLimit = 60;
switchView('catalog');
if (root && typeof root.scrollIntoView === 'function') {
try { root.scrollIntoView({ behavior: 'smooth', block: 'start' }); } catch (_) {}
}
}
function loadInitialCatalog() {
var inline = window.__HM_INLINE_DATA__;
if (inline) {
return Promise.all([
inline.indexGz ? decodeGzipBase64Json(inline.indexGz) : Promise.resolve(inline.index || {}),
inline.hodGz ? decodeGzipBase64Json(inline.hodGz) : Promise.resolve(inline.hod || {}),
inline.hymnsGz ? decodeGzipBase64Json(inline.hymnsGz) : Promise.resolve(inline.hymns || null)
]).then(function (res) {
appState.indexMap = res[0] || {};
appState.hodMap = res[1] || {};
if (res[2]) {
Object.keys(res[2]).forEach(function (k) { appState.hymnCache.set(k, res[2][k]); });
}
appState.allKeys = Object.keys(appState.indexMap).sort(function (a, b) { return Number(a) - Number(b); });
buildCategoryIndex();
});
}
var prefix = baseUrl ? (baseUrl + '/') : '';
return Promise.all([
fetch(prefix + 'data/hymns-index.json').then(function (r) { return r.json(); }),
fetch(prefix + 'data/hymns-of-the-day.json').then(function (r) { return r.json(); }).catch(function () { return {}; })
]).then(function (res) {
appState.indexMap = res[0] || {};
appState.hodMap = res[1] || {};
appState.allKeys = Object.keys(appState.indexMap).sort(function (a, b) { return Number(a) - Number(b); });
buildCategoryIndex();
});
}
function ensureHymnLoaded(hymnKey) {
var k = String(hymnKey);
if (appState.hymnCache.has(k)) return Promise.resolve(appState.hymnCache.get(k));
var prefix = baseUrl ? (baseUrl + '/') : '';
return fetch(prefix + 'data/hymns/' + k + '.json').then(function (r) {
if (!r.ok) throw new Error('Himno ' + k + ' no encontrado');
return r.json();
}).then(function (doc) {
appState.hymnCache.set(k, doc);
if (appState.indexMap && appState.indexMap[k] && doc && doc.credits && !appState.indexMap[k].cr) {
appState.indexMap[k].cr = doc.credits;
buildCategoryIndex();
}
return doc;
});
}
var _aboutPromises = {};
var _aboutInlinePromise = null;
function normalizeAboutMap(raw, kind) {
var src = (raw && raw.entries && typeof raw.entries === 'object') ? raw.entries : (raw && typeof raw === 'object' ? raw : {});
var out = {};
Object.keys(src).forEach(function (k) {
var entry = src[k];
if (!entry || typeof entry !== 'object') return;
if (kind === 'hymns') {
out[String(k)] = entry;
} else {
out[k] = entry;
var nk = normCatKey(k);
if (nk && !out[nk]) out[nk] = entry;
if (entry.name) {
var nn = normCatKey(entry.name);
if (nn && !out[nn]) out[nn] = entry;
}
}
});
return out;
}
function ensureAboutLoaded(kind) {
if (kind !== 'hymns' && kind !== 'tunes' && kind !== 'authors') return Promise.resolve({});
if (appState.aboutRepo[kind]) return Promise.resolve(appState.aboutRepo[kind]);
if (_aboutPromises[kind]) return _aboutPromises[kind];
var inline = window.__HM_INLINE_DATA__;
if (inline && inline.about && inline.about[kind]) {
appState.aboutRepo[kind] = normalizeAboutMap(inline.about[kind], kind);
return Promise.resolve(appState.aboutRepo[kind]);
}
if (inline && inline.aboutGz) {
if (!_aboutInlinePromise) {
_aboutInlinePromise = decodeGzipBase64Json(inline.aboutGz).then(function (bundle) {
var b = bundle || {};
appState.aboutRepo.hymns = normalizeAboutMap(b.hymns || {}, 'hymns');
appState.aboutRepo.tunes = normalizeAboutMap(b.tunes || {}, 'tunes');
appState.aboutRepo.authors = normalizeAboutMap(b.authors || {}, 'authors');
return appState.aboutRepo;
}).catch(function () {
appState.aboutRepo.hymns = appState.aboutRepo.hymns || {};
appState.aboutRepo.tunes = appState.aboutRepo.tunes || {};
appState.aboutRepo.authors = appState.aboutRepo.authors || {};
return appState.aboutRepo;
});
}
_aboutPromises[kind] = _aboutInlinePromise.then(function () { return appState.aboutRepo[kind] || {}; });
return _aboutPromises[kind];
}
var prefix = baseUrl ? (baseUrl + '/') : '';
_aboutPromises[kind] = fetch(prefix + 'data/about/' + kind + '.json').then(function (r) {
if (!r.ok) throw new Error('About ' + kind + ' not found');
return r.json();
}).then(function (raw) {
appState.aboutRepo[kind] = normalizeAboutMap(raw, kind);
return appState.aboutRepo[kind];
}).catch(function () {
appState.aboutRepo[kind] = {};
return appState.aboutRepo[kind];
});
return _aboutPromises[kind];
}
function getAboutEntry(kind, key) {
var map = appState.aboutRepo && appState.aboutRepo[kind];
if (!map || key == null) return null;
var kStr = String(key);
if (map[kStr]) return map[kStr];
if (kind !== 'hymns') {
var nk = normCatKey(kStr);
if (nk && map[nk]) return map[nk];
}
return null;
}
function toParagraphList(val) {
if (!val) return [];
if (Array.isArray(val)) {
return val.map(function (x) { return String(x == null ? '' : x).trim(); }).filter(Boolean);
}
var s = String(val).trim();
if (!s) return [];
return s.split(/\n\s*\n/).map(function (p) { return p.trim(); }).filter(Boolean);
}
function renderAboutSectionHtml(opts) {
var kind = opts && opts.kind ? opts.kind : 'hymn';
var entry = opts && opts.entry ? opts.entry : null;
if (entry && entry.hidden === true) return '';
var isHymn = kind === 'hymn';
var isTune = kind === 'tune';
var kicker = isHymn
? 'Acerca de este himno'
: (isTune ? 'Historia de la melod\u00eda' : 'Biograf\u00eda');
var wrapCls = 'hm-about-section ' + (isHymn ? 'hm-about-hymn' : 'hm-about-cat');
var metaParts = [];
if (isHymn) {
if (opts.key) metaParts.push('Himno ' + String(opts.key));
if (entry && entry.tradition) metaParts.push(String(entry.tradition));
else if (entry && entry.lutheran === true) metaParts.push('Tradici\u00f3n luterana');
} else if (isTune) {
var meterVal = (entry && entry.meter) || (opts.meta && opts.meta.meter) || '';
if (meterVal) metaParts.push('M\u00e9trica ' + meterVal);
if (entry && entry.origin_year) metaParts.push(String(entry.origin_year));
if (entry && entry.composer) metaParts.push(String(entry.composer));
if (entry && entry.tradition) metaParts.push(String(entry.tradition));
else if (entry && entry.lutheran === true) metaParts.push('Tradici\u00f3n luterana');
} else {
if (entry && entry.dates) metaParts.push(String(entry.dates));
var roleLbl = '';
if (entry && Array.isArray(entry.roles) && entry.roles.length) {
var hasA = entry.roles.indexOf('author') !== -1;
var hasC = entry.roles.indexOf('composer') !== -1;
roleLbl = (hasA && hasC) ? 'Autor y compositor' : (hasA ? 'Autor / traductor' : (hasC ? 'Compositor / arreglista' : ''));
} else if (kind === 'creator') roleLbl = 'Autor y compositor';
else if (kind === 'author') roleLbl = 'Autor / traductor';
else if (kind === 'composer') roleLbl = 'Compositor / arreglista';
if (roleLbl) metaParts.push(roleLbl);
if (entry && entry.tradition) metaParts.push(String(entry.tradition));
else if (entry && entry.lutheran === true) metaParts.push('Tradici\u00f3n luterana');
}
var bodyParts = [];
var summaryParas = toParagraphList(entry && entry.summary);
if (summaryParas.length) {
summaryParas.forEach(function (p) {
bodyParts.push('<p class="hm-about-lead">' + escHtml(p) + '</p>');
});
}
var subSections = [];
if (isHymn) {
subSections = [
{ label: 'Historia y origen', val: entry && entry.history },
{ label: 'Reflexi\u00f3n teol\u00f3gica', val: entry && entry.theology },
{ label: 'Uso lit\u00fargico', val: entry && entry.liturgical_use },
{ label: 'Comentario', val: entry && (entry.body || entry.paragraphs || entry.text) }
];
} else if (isTune) {
subSections = [
{ label: 'Historia y origen', val: entry && entry.history },
{ label: 'Notas musicales', val: entry && entry.musical_notes },
{ label: 'Comentario', val: entry && (entry.body || entry.paragraphs || entry.text) }
];
} else {
subSections = [
{ label: 'Rese\u00f1a biogr\u00e1fica', val: entry && entry.bio },
{ label: 'Obra himnol\u00f3gica', val: entry && entry.notable_works },
{ label: 'Comentario', val: entry && (entry.body || entry.paragraphs || entry.text) }
];
}
subSections.forEach(function (sec) {
var paras = toParagraphList(sec.val);
if (!paras.length) return;
if (sec.label && (summaryParas.length > 0 || subSections.length > 1)) {
bodyParts.push('<div class="hm-about-subhead">' + escHtml(sec.label) + '</div>');
}
paras.forEach(function (p) {
bodyParts.push('<p>' + escHtml(p) + '</p>');
});
});
var sourcesList = toParagraphList(entry && entry.sources);
var sourcesHtml = sourcesList.length
? '<div class="hm-about-sources"><b>Fuentes:</b> ' + escHtml(sourcesList.join(' \u00b7 ')) + '</div>'
: '';
var emptyText = isHymn
? 'Pr\u00f3ximamente: nota hist\u00f3rica, teol\u00f3gica y lit\u00fargica sobre este himno.'
: (isTune
? 'Pr\u00f3ximamente: rese\u00f1a hist\u00f3rica y notas musicales sobre esta melod\u00eda.'
: 'Pr\u00f3ximamente: nota biogr\u00e1fica e hist\u00f3rica sobre este autor o compositor.');
var bodyHtml = '';
if (bodyParts.length) {
bodyHtml = bodyParts.join('');
} else if (opts && opts.isLoading) {
bodyHtml = '<p class="hm-about-empty">Cargando informaci\u00f3n\u2026</p>';
} else {
bodyHtml = '<p class="hm-about-empty">' + escHtml(emptyText) + '</p>';
}
var linksHtml = '';
if (isHymn && opts && opts.catInfo) {
var ci = opts.catInfo;
var linkGroups = [];
if (ci.tuneKey && ci.tuneLabel) {
var tCnt = getCategoryKeys('tune', ci.tuneKey).length;
linkGroups.push(
'<span class="hm-about-link-group"><span>Melod\u00eda:</span> ' +
'<button type="button" class="hm-meta-link" data-cat-type="tune" data-cat-key="' + escHtml(ci.tuneKey) + '" data-cat-label="' + escHtml(ci.tuneLabel) + '">' +
escHtml(ci.tuneLabel) + (tCnt > 1 ? ' <span class="hm-link-cnt">(' + tCnt + ')</span>' : '') +
'</button></span>'
);
}
var peopleMap = {};
var peopleOrder = [];
(ci.authors || []).forEach(function (a) {
if (!a || !a.key) return;
if (!peopleMap[a.key]) { peopleMap[a.key] = { key: a.key, label: a.label, isA: true, isC: false }; peopleOrder.push(a.key); }
else peopleMap[a.key].isA = true;
});
(ci.composers || []).forEach(function (c) {
if (!c || !c.key) return;
if (!peopleMap[c.key]) { peopleMap[c.key] = { key: c.key, label: c.label, isA: false, isC: true }; peopleOrder.push(c.key); }
else peopleMap[c.key].isC = true;
});
if (peopleOrder.length) {
var pBtns = peopleOrder.map(function (pk) {
var po = peopleMap[pk];
var pType = (po.isA && po.isC) ? 'creator' : (po.isA ? 'author' : 'composer');
var pCnt = getCategoryKeys(pType, po.key).length;
return '<button type="button" class="hm-meta-link" data-cat-type="' + pType + '" data-cat-key="' + escHtml(po.key) + '" data-cat-label="' + escHtml(po.label) + '">' +
escHtml(po.label) + (pCnt > 1 ? ' <span class="hm-link-cnt">(' + pCnt + ')</span>' : '') +
'</button>';
}).join(' \u00b7 ');
linkGroups.push('<span class="hm-about-link-group"><span>Autores y compositores:</span> ' + pBtns + '</span>');
}
if (linkGroups.length) {
linksHtml = '<div class="hm-about-links">' + linkGroups.join('') + '</div>';
}
}
return '<section class="' + wrapCls + '" aria-label="' + escHtml(kicker) + '">' +
'<div class="hm-about-head">' +
'<span class="hm-about-kicker">' + escHtml(kicker) + '</span>' +
(metaParts.length ? '<span class="hm-about-meta">' + escHtml(metaParts.join(' \u00b7 ')) + '</span>' : '') +
'</div>' +
'<div class="hm-about-body">' + bodyHtml + '</div>' +
sourcesHtml +
linksHtml +
'</section>';
}
function updateUrlDeepLink() {
try {
var u = new URL(window.location.href);
if (appState.view === 'sing') { u.searchParams.set('himno', appState.hymnKey); u.searchParams.delete('vista'); }
else { u.searchParams.delete('himno'); if (appState.view === 'salterio') u.searchParams.set('vista', 'salterio'); else u.searchParams.delete('vista'); }
if (appState.playlist.length) u.searchParams.set('lista', appState.playlist.join(','));
else u.searchParams.delete('lista');
window.history.replaceState(null, '', u.toString());
} catch (_) {}
}
function getSharePlaylistUrl() {
try {
var u = new URL(window.location.href);
if (appState.playlist.length) u.searchParams.set('lista', appState.playlist.join(','));
if (appState.playlist.length) u.searchParams.set('himno', appState.playlist[0]);
if (typeof syncState !== 'undefined' && syncState && syncState.role === 'host' && syncState.code) u.searchParams.set('sync', syncState.code);
return u.toString();
} catch (_) {
return window.location.href;
}
}
function toggleFavorite(hymnKey) {
var k = String(hymnKey);
var i = appState.favorites.indexOf(k);
if (i === -1) appState.favorites.unshift(k);
else appState.favorites.splice(i, 1);
persist();
}
function addRecent(hymnKey) {
var k = String(hymnKey);
appState.recents = [k].concat(appState.recents.filter(function (x) { return x !== k; })).slice(0, 12);
persist();
}
function toggleInPlaylist(hymnKey) {
var k = String(hymnKey);
var i = appState.playlist.indexOf(k);
if (i === -1) appState.playlist.push(k);
else appState.playlist.splice(i, 1);
els.plBadge.textContent = String(appState.playlist.length);
persist();
updateUrlDeepLink();
}
function computeFilteredKeys() {
var base = appState.allKeys;
if (appState.activeCategory) {
var catKeys = getCategoryKeys(appState.activeCategory.type, appState.activeCategory.key);
base = catKeys.filter(function (k) { return Boolean(appState.indexMap[k]); });
} else if (appState.listMode === 'favs') {
var favSet = new Set(appState.favorites);
base = base.filter(function (k) { return favSet.has(k); });
} else if (appState.listMode === 'recents') {
base = appState.recents.filter(function (k) { return Boolean(appState.indexMap[k]); });
}
if (!appState.activeCategory) {
if (appState.activeSection !== 'ALL') {
base = base.filter(function (k) { return appState.indexMap[k].s === appState.activeSection; });
} else if (appState.activeSuperGroup !== 'all') {
var sg = SUPERGROUPS.find(function (x) { return x.id === appState.activeSuperGroup; });
if (sg) {
base = base.filter(function (k) { return sg.sections.indexOf(appState.indexMap[k].s) !== -1; });
}
}
}
if (appState.hymnLutheran !== 'all' && appState.aboutRepo && appState.aboutRepo.hymns) {
base = base.filter(function (k) {
var he = getAboutEntry('hymns', k);
if (appState.hymnLutheran === 'lutheran') return Boolean(he && he.lutheran === true);
if (appState.hymnLutheran === 'non_lutheran') return Boolean(he && he.lutheran === false);
return true;
});
}
var q = normSearch(appState.query);
if (q) {
var blobs = appState.catIndex && appState.catIndex.searchBlobs;
if (blobs) {
base = base.filter(function (k) {
var b = blobs.get(k);
return b ? b.indexOf(q) !== -1 : k.indexOf(q) !== -1;
});
} else {
base = base.filter(function (k) {
var m = appState.indexMap[k];
return k.indexOf(q) !== -1 || normSearch(m.t).indexOf(q) !== -1;
});
}
}
return base;
}
function renderCategoryDirectoryHtml() {
if (!appState.catIndex || !appState.catDirMode) return '';
var mode = appState.catDirMode;
var dirData = appState.catIndex.dirs[mode];
if (!dirData) return '';
var catTypeMap = { topics: 'topic', tunes: 'tune', meters: 'meter', authors: 'author', composers: 'composer', scripture: 'scripture' };
var dirTitleMap = {
topics: '\u00cdndice de Temas',
tunes: '\u00cdndice de Melod\u00edas',
meters: '\u00cdndice de M\u00e9tricas',
authors: '\u00cdndice de Autores',
composers: '\u00cdndice de Compositores',
scripture: '\u00cdndice de Escrituras'
};
var catType = catTypeMap[mode] || 'tune';
var dirTitle = dirTitleMap[mode] || '\u00cdndice';
var q = normSearch(appState.query);
var isScripture = mode === 'scripture';
var hasLuthFilter = (mode === 'authors' || mode === 'composers' || mode === 'tunes');
var dirAboutKind = mode === 'tunes' ? 'tunes' : 'authors';
var dirAboutLoaded = hasLuthFilter && Boolean(appState.aboutRepo && appState.aboutRepo[dirAboutKind]);
if (hasLuthFilter && !dirAboutLoaded) {
(function (mSnap, rk) {
ensureAboutLoaded(rk).then(function () {
if (appState.view === 'catalog' && appState.catDirMode === mSnap) renderCatalogView();
});
})(mode, dirAboutKind);
}
var activeSort = isScripture ? (appState.catDirSort === 'count' || appState.catDirSort === 'alpha' ? appState.catDirSort : 'bible') : (appState.catDirSort === 'alpha' ? 'alpha' : 'count');
var sourceArr = isScripture
? (activeSort === 'count' ? dirData.byCount : (activeSort === 'alpha' ? dirData.byAlpha : dirData.byBible))
: (activeSort === 'alpha' ? dirData.byAlpha : dirData.byCount);
var activeLuthMode = hasLuthFilter ? appState.catDirLutheran : 'all';
var items = (!appState.catDirSharedOnly && !q && activeLuthMode === 'all') ? sourceArr : sourceArr.filter(function (entry) {
if (!isScripture && appState.catDirSharedOnly && entry.keys.length < 2) return false;
if (q && entry.searchNorm.indexOf(q) === -1) return false;
if (hasLuthFilter && activeLuthMode !== 'all' && dirAboutLoaded) {
var ae = getAboutEntry(dirAboutKind, entry.key);
if (activeLuthMode === 'lutheran' && !(ae && ae.lutheran === true)) return false;
if (activeLuthMode === 'non_lutheran' && !(ae && ae.lutheran === false)) return false;
}
return true;
});
var sharedTotal = dirData.sharedTotal;
var renderCard = function (entry) {
var cntTxt = entry.keys.length === 1 ? '1 himno' : (entry.keys.length + ' himnos');
var luthBadge = '';
if (hasLuthFilter && dirAboutLoaded) {
var aeCard = getAboutEntry(dirAboutKind, entry.key);
if (aeCard && aeCard.lutheran === true) {
luthBadge = '<span class="hm-luth-tag">Luterano</span>';
}
}
return '<button type="button" class="hm-cat-card" data-cat-type="' + catType + '" data-cat-key="' + escHtml(entry.key) + '" data-cat-label="' + escHtml(entry.label) + '">' +
'<div class="hm-cat-card-top">' +
'<span class="hm-cat-card-name">' + escHtml(entry.label) + '</span>' +
'<span class="hm-cat-card-badges">' + luthBadge + '<span class="hm-cat-card-cnt">' + cntTxt + '</span></span>' +
'</div>' +
'<div class="hm-cat-card-nums">' + escHtml(entry.preview) + '</div>' +
'</button>';
};
var bodyHtml = '';
var shownCount = items.length;
var moreBtn = '';
if (isScripture && activeSort === 'bible') {
var ot = items.filter(function (e) { return e.testament === 'AT'; });
var nt = items.filter(function (e) { return e.testament === 'NT'; });
if (ot.length) {
bodyHtml += '<h3 class="hm-testament-head">Antiguo Testamento (' + ot.length + ' libros)</h3><div class="hm-cat-dir-grid">' + ot.map(renderCard).join('') + '</div>';
}
if (nt.length) {
bodyHtml += '<h3 class="hm-testament-head">Nuevo Testamento (' + nt.length + ' libros)</h3><div class="hm-cat-dir-grid">' + nt.map(renderCard).join('') + '</div>';
}
if (!bodyHtml) {
bodyHtml = '<div style="padding:24px;text-align:center;color:var(--hm-muted);">No se encontraron libros b\u00edblicos con este filtro.</div>';
}
} else {
var slice = items.slice(0, appState.catalogLimit);
shownCount = slice.length;
var cards = slice.map(renderCard).join('');
if (!cards) {
cards = '<div style="padding:24px;text-align:center;color:var(--hm-muted);">No se encontraron categor\u00edas con este filtro.</div>';
}
bodyHtml = '<div class="hm-cat-dir-grid">' + cards + '</div>';
if (items.length > appState.catalogLimit) {
moreBtn = '<div class="hm-more-wrap"><button type="button" class="hm-chip is-active" id="hmBtnShowMore">Mostrar m\u00e1s (' + (items.length - appState.catalogLimit) + ' restantes)</button></div>';
}
}
var subLine = isScripture
? ('Mostrando ' + shownCount + ' de ' + items.length + ' libros b\u00edblicos en el himnario')
: ('Mostrando ' + shownCount + ' de ' + items.length + ' categor\u00edas (' + sharedTotal + ' compartidas por 2+ himnos)');
var toolsHtml = isScripture
? '<button type="button" class="hm-mini-btn' + (activeSort === 'bible' ? ' is-on' : '') + '" data-catdir-sort="bible">Orden b\u00edblico</button>' +
'<button type="button" class="hm-mini-btn' + (activeSort === 'count' ? ' is-on' : '') + '" data-catdir-sort="count">M\u00e1s himnos</button>' +
'<button type="button" class="hm-mini-btn' + (activeSort === 'alpha' ? ' is-on' : '') + '" data-catdir-sort="alpha">A\u2013Z</button>'
: '<button type="button" class="hm-mini-btn' + (activeSort === 'count' ? ' is-on' : '') + '" data-catdir-sort="count">M\u00e1s himnos</button>' +
'<button type="button" class="hm-mini-btn' + (activeSort === 'alpha' ? ' is-on' : '') + '" data-catdir-sort="alpha">A\u2013Z</button>' +
'<button type="button" class="hm-mini-btn' + (appState.catDirSharedOnly ? ' is-on' : '') + '" id="hmBtnCatShared">Solo compartidas (2+)</button>' +
(hasLuthFilter
? '<button type="button" class="hm-mini-btn' + (appState.catDirLutheran === 'lutheran' ? ' is-on' : '') + '" data-catdir-luth="lutheran">Luteranos</button>' +
'<button type="button" class="hm-mini-btn' + (appState.catDirLutheran === 'non_lutheran' ? ' is-on' : '') + '" data-catdir-luth="non_lutheran">No luteranos</button>'
: '');
return '<div class="hm-cat-dir-head">' +
'<div><h2 class="hm-cat-dir-title">' + dirTitle + '</h2>' +
'<span style="font-size:12.5px;color:var(--hm-muted);">' + subLine + '</span></div>' +
'<div class="hm-cat-dir-tools">' + toolsHtml + '</div>' +
'</div>' +
bodyHtml +
moreBtn;
}
var _catalogShellReady = false;
var _catalogSearchInput = null;
var _catalogSearchClear = null;
var _catalogDynamic = null;
function computeGlobalSearchMatches(rawQuery) {
var q = normSearch(rawQuery);
if (!q || !appState.indexMap) return [];
var blobs = appState.catIndex && appState.catIndex.searchBlobs;
var exact = [];
var numPrefix = [];
var titlePrefix = [];
var rest = [];
appState.allKeys.forEach(function (k) {
var b = blobs ? blobs.get(k) : null;
var m = appState.indexMap[k];
var hit = b ? (b.indexOf(q) !== -1) : (k.indexOf(q) !== -1 || (m && normSearch(m.t).indexOf(q) !== -1));
if (!hit) return;
if (k === q) exact.push(k);
else if (/^\d+$/.test(q) && k.indexOf(q) === 0) numPrefix.push(k);
else if (m && normSearch(m.t).indexOf(q) === 0) titlePrefix.push(k);
else rest.push(k);
});
return exact.concat(numPrefix, titlePrefix, rest);
}
function closeSingSearchPop() {
if (els.searchPop) {
els.searchPop.hidden = true;
els.searchPop.innerHTML = '';
}
}
function renderSingSearchPop() {
if (!els.searchPop) return;
if (appState.view !== 'sing') {
closeSingSearchPop();
return;
}
var qTrim = String(appState.query || '').trim();
if (!qTrim) {
closeSingSearchPop();
return;
}
var matches = computeGlobalSearchMatches(qTrim);
if (!matches.length) {
els.searchPop.innerHTML = '<div class="hm-search-pop-empty">No se encontraron himnos para \u201c' + escHtml(qTrim) + '\u201d.</div>';
els.searchPop.hidden = false;
return;
}
var top = matches.slice(0, 10);
var rowsHtml = top.map(function (k, idx) {
var m = appState.indexMap[k] || {};
var subBits = [];
if (m.s) subBits.push(m.s);
if (m.tn) subBits.push(m.tn);
return '<button type="button" class="hm-search-pop-item' + (idx === 0 ? ' is-hi' : '') + '" role="option" data-sing-search-hymn="' + escHtml(k) + '">' +
'<span class="hm-search-pop-main">' +
'<span class="hm-sp-num">' + escHtml(k) + '</span>' +
'<span class="hm-sp-title">' + escHtml(m.t || ('Himno ' + k)) + '</span>' +
'</span>' +
(subBits.length ? '<span class="hm-sp-meta">' + escHtml(subBits.join(' \u00b7 ')) + '</span>' : '') +
'</button>';
}).join('');
var footHtml = '<div class="hm-search-pop-foot">' +
'<button type="button" class="hm-search-pop-all" id="hmSingSearchViewAll">' +
(matches.length > 10
? ('Ver los ' + matches.length + ' resultados en el \u00cdndice General \u2192')
: 'Ver en el \u00cdndice General \u2192') +
'</button></div>';
els.searchPop.innerHTML = rowsHtml + footHtml;
els.searchPop.hidden = false;
}
function jumpFromSingSearch(hymnKey) {
appState.query = '';
if (els.searchInput) {
els.searchInput.value = '';
els.searchInput.blur();
}
if (els.searchClear) els.searchClear.hidden = true;
closeSingSearchPop();
openHymn(hymnKey);
}
function openFullSearchInCatalog() {
closeSingSearchPop();
appState.activeCategory = null;
appState.catDirMode = null;
appState.openCardBible = null;
appState.activeSuperGroup = 'all';
appState.activeSection = 'ALL';
appState.listMode = 'all';
appState.catalogLimit = 48;
switchView('catalog');
}
function ensureCatalogShell() {
if (_catalogShellReady) return;
_catalogShellReady = true;
els.viewCatalog.innerHTML = '<div id="hmCatalogDynamic"></div>';
_catalogSearchInput = els.searchInput;
_catalogSearchClear = els.searchClear;
_catalogDynamic = document.getElementById('hmCatalogDynamic');
els.viewCatalog.addEventListener('change', function (ev) {
var sel = ev.target && ev.target.closest && ev.target.closest('[data-bible-ver]');
if (sel && HM_BIBLE_VERSIONS[sel.value]) {
appState.bibleVersion = sel.value;
persist();
renderCatalogView();
}
});
els.viewCatalog.addEventListener('click', function (ev) {
var target = ev.target;
var scBtn = target.closest('[data-sc-hymn]');
if (scBtn) {
ev.stopPropagation();
var hk = scBtn.getAttribute('data-sc-hymn');
var rIdx = Number(scBtn.getAttribute('data-sc-idx'));
if (appState.openCardBible && appState.openCardBible.hymnKey === hk && appState.openCardBible.refIdx === rIdx) {
appState.openCardBible = null;
} else {
appState.openCardBible = { hymnKey: hk, refIdx: rIdx };
}
renderCatalogView();
return;
}
if (target.closest('[data-bible-close]')) {
ev.stopPropagation();
appState.openCardBible = null;
renderCatalogView();
return;
}
var favBtn = target.closest('[data-fav]');
if (favBtn) {
ev.stopPropagation();
toggleFavorite(favBtn.getAttribute('data-fav'));
renderCatalogView();
return;
}
var plBtn = target.closest('[data-pl]');
if (plBtn) {
ev.stopPropagation();
toggleInPlaylist(plBtn.getAttribute('data-pl'));
renderCatalogView();
return;
}
var catLink = target.closest('[data-cat-type]');
if (catLink) {
ev.stopPropagation();
openCategory(catLink.getAttribute('data-cat-type'), catLink.getAttribute('data-cat-key'), catLink.getAttribute('data-cat-label'));
return;
}
if (target.closest('[data-bible-panel]')) {
ev.stopPropagation();
return;
}
var catDirBtn = target.closest('[data-catdir]');
if (catDirBtn) {
var nextDir = catDirBtn.getAttribute('data-catdir');
var prevDir = appState.catDirMode;
appState.catDirMode = nextDir;
if (nextDir === 'scripture') appState.catDirSort = 'bible';
else if (appState.catDirSort === 'bible') appState.catDirSort = 'count';
if (!((prevDir === 'authors' || prevDir === 'composers') && (nextDir === 'authors' || nextDir === 'composers'))) {
appState.catDirLutheran = 'all';
}
appState.activeCategory = null;
appState.openCardBible = null;
appState.listMode = 'all';
appState.catalogLimit = 60;
renderCatalogView();
return;
}
var dirLuthBtn = target.closest('[data-catdir-luth]');
if (dirLuthBtn) {
var wantDirL = dirLuthBtn.getAttribute('data-catdir-luth');
appState.catDirLutheran = (appState.catDirLutheran === wantDirL) ? 'all' : wantDirL;
appState.catalogLimit = 60;
renderCatalogView();
return;
}
var hymnLuthBtn = target.closest('[data-hymn-luth]');
if (hymnLuthBtn) {
var wantHL = hymnLuthBtn.getAttribute('data-hymn-luth');
appState.hymnLutheran = (appState.hymnLutheran === wantHL) ? 'all' : wantHL;
appState.catalogLimit = 48;
if (appState.hymnLutheran !== 'all' && !(appState.aboutRepo && appState.aboutRepo.hymns)) {
ensureAboutLoaded('hymns').then(function () {
if (appState.view === 'catalog') renderCatalogView();
});
}
renderCatalogView();
return;
}
var sortBtn = target.closest('[data-catdir-sort]');
if (sortBtn) {
appState.catDirSort = sortBtn.getAttribute('data-catdir-sort') || 'count';
renderCatalogView();
return;
}
if (target.closest('#hmBtnCatShared')) {
appState.catDirSharedOnly = !appState.catDirSharedOnly;
appState.catalogLimit = 60;
renderCatalogView();
return;
}
if (target.closest('#hmBtnClearCat')) {
appState.activeCategory = null;
appState.openCardBible = null;
appState.catalogLimit = 48;
renderCatalogView();
return;
}
var lmBtn = target.closest('[data-listmode]');
if (lmBtn) {
appState.listMode = lmBtn.getAttribute('data-listmode');
appState.catDirMode = null;
appState.activeCategory = null;
appState.openCardBible = null;
appState.catalogLimit = 48;
renderCatalogView();
return;
}
var sgBtn = target.closest('[data-sg]');
if (sgBtn) {
var sgId = sgBtn.getAttribute('data-sg');
appState.activeSuperGroup = (appState.activeSuperGroup === sgId) ? 'all' : sgId;
appState.activeSection = 'ALL';
appState.catalogLimit = 48;
renderCatalogView();
return;
}
var secBtn = target.closest('[data-sec]');
if (secBtn) {
appState.activeSection = secBtn.getAttribute('data-sec');
appState.catalogLimit = 48;
renderCatalogView();
return;
}
if (target.closest('#hmBtnResetFilters')) {
appState.query = '';
appState.listMode = 'all';
appState.activeSuperGroup = 'all';
appState.activeSection = 'ALL';
appState.activeCategory = null;
appState.catDirMode = null;
appState.hymnLutheran = 'all';
appState.catDirLutheran = 'all';
appState.openCardBible = null;
renderCatalogView();
return;
}
if (target.closest('#hmBtnShowMore')) {
appState.catalogLimit += 60;
renderCatalogView();
return;
}
if (target.closest('#hmBtnLoadSundayPlaylist')) {
var dayInf = getLiturgicalDayCached(appState.adventColor);
var hodE = (appState.hodMap && appState.hodMap[dayInf.dayKey]) ? appState.hodMap[dayInf.dayKey] : null;
if (hodE) {
var arr = [String(hodE.p)].concat((hodE.a || []).slice(0, 3).map(String));
var uniq = [];
arr.forEach(function (x) { if (appState.indexMap[x] && uniq.indexOf(x) === -1) uniq.push(x); });
appState.playlist = uniq;
persist();
updateUrlDeepLink();
switchView('playlist');
}
return;
}
var openEl = target.closest('[data-open-hymn]');
if (openEl) {
openHymn(openEl.getAttribute('data-open-hymn'));
}
});
}
function renderCatalogView() {
if (!appState.indexMap) return;
ensureCatalogShell();
if (_catalogSearchInput && _catalogSearchInput.value !== appState.query) {
_catalogSearchInput.value = appState.query;
}
if (_catalogSearchClear) {
_catalogSearchClear.hidden = !appState.query;
}
els.totalBadge.textContent = String(appState.allKeys.length);
els.plBadge.textContent = String(appState.playlist.length);
var dayInfo = getLiturgicalDayCached(appState.adventColor);
var hodEntry = (appState.hodMap && appState.hodMap[dayInfo.dayKey]) ? appState.hodMap[dayInfo.dayKey] : null;
var hodHtml = '';
if (hodEntry && !appState.activeCategory && !appState.catDirMode) {
var hodNums = [];
if (hodEntry.p) hodNums.push({ n: String(hodEntry.p), pri: true });
if (Array.isArray(hodEntry.a)) {
hodEntry.a.forEach(function (num) {
if (String(num) !== String(hodEntry.p)) hodNums.push({ n: String(num), pri: false });
});
}
var pills = hodNums.slice(0, 5).map(function (it) {
var meta = appState.indexMap[it.n];
if (!meta) return '';
return '<button type="button" class="hm-hod-pill' + (it.pri ? ' is-primary' : '') + '" data-open-hymn="' + it.n + '">' +
'<b>' + it.n + '</b> ' + escHtml(meta.t) + (it.pri ? ' \u2605' : '') + '</button>';
}).join('');
hodHtml =
'<section class="hm-spotlight">' +
'<div class="hm-spotlight-head">' +
'<div><div class="hm-spotlight-kicker">Hoy en la Iglesia \u00b7 ' + escHtml(dayInfo.season) + '</div>' +
'<h2 class="hm-spotlight-day">' + escHtml(dayInfo.label) + '</h2></div>' +
'<button type="button" class="hm-chip" id="hmBtnLoadSundayPlaylist">+ Cargar domingo en Lista</button>' +
'</div>' +
'<div class="hm-spotlight-pills">' + pills + '</div>' +
'</section>';
}
var qTrim = appState.query.trim();
var jumpBannerHtml = '';
if (/^\d{3,4}$/.test(qTrim) && appState.indexMap[qTrim]) {
var jm = appState.indexMap[qTrim];
jumpBannerHtml =
'<div class="hm-jump-banner">' +
'<span><b>Himno ' + qTrim + '</b> \u2014 ' + escHtml(jm.t) + ' <i>(' + escHtml(jm.s) + ')</i></span>' +
'<button type="button" class="hm-jump-btn" data-open-hymn="' + qTrim + '">Abrir Himno ' + qTrim + ' \u2192</button>' +
'</div>';
}
var catBannerHtml = '';
var catAboutHtml = '';
var pendingCatAbout = null;
var filtered = [];
var mainBodyHtml = '';
if (appState.catDirMode) {
mainBodyHtml = renderCategoryDirectoryHtml();
} else {
if (appState.hymnLutheran !== 'all' && !(appState.aboutRepo && appState.aboutRepo.hymns)) {
ensureAboutLoaded('hymns').then(function () {
if (appState.view === 'catalog') renderCatalogView();
});
}
filtered = computeFilteredKeys();
if (appState.activeCategory) {
var ac = appState.activeCategory;
var kickerMap = {
topic: 'Categor\u00eda \u00b7 Tema',
tune: 'Categor\u00eda \u00b7 Melod\u00eda',
meter: 'Categor\u00eda \u00b7 M\u00e9trica',
scripture: 'Categor\u00eda \u00b7 Escritura',
author: 'Categor\u00eda \u00b7 Autor',
composer: 'Categor\u00eda \u00b7 Compositor',
creator: 'Categor\u00eda \u00b7 Autor y Compositor'
};
var kickerLbl = kickerMap[ac.type] || 'Categor\u00eda';
var subTxt = ac.type === 'topic'
? (filtered.length === 1 ? '1 himno en este tema' : (filtered.length + ' himnos en este tema'))
: (ac.type === 'tune'
? (filtered.length === 1 ? '1 himno usa esta melod\u00eda' : (filtered.length + ' himnos comparten esta melod\u00eda'))
: (ac.type === 'meter'
? (filtered.length === 1 ? '1 himno con esta m\u00e9trica' : (filtered.length + ' himnos comparten esta m\u00e9trica'))
: (ac.type === 'scripture'
? (filtered.length === 1 ? '1 himno cita este libro (ordenado por cap\u00edtulo y vers\u00edculo)' : (filtered.length + ' himnos citan este libro (ordenados por cap\u00edtulo y vers\u00edculo)'))
: (ac.type === 'author'
? (filtered.length === 1 ? '1 himno con letra de este autor' : (filtered.length + ' himnos con letra de este autor'))
: (ac.type === 'composer'
? (filtered.length === 1 ? '1 himno con m\u00fasica de este compositor' : (filtered.length + ' himnos con m\u00fasica de este compositor'))
: (filtered.length === 1 ? '1 himno de este autor y compositor' : (filtered.length + ' himnos de este autor y compositor')))))));
var crossBtns = '';
if (appState.catIndex) {
var aCnt = getCategoryKeys('author', ac.key).length;
var cCnt = getCategoryKeys('composer', ac.key).length;
if (ac.type === 'author' && cCnt > 0) {
crossBtns += '<button type="button" class="hm-mini-btn" data-cat-type="composer" data-cat-key="' + escHtml(ac.key) + '" data-cat-label="' + escHtml(ac.label) + '">Tambi\u00e9n compositor (' + cCnt + ')</button>';
} else if (ac.type === 'composer' && aCnt > 0) {
crossBtns += '<button type="button" class="hm-mini-btn" data-cat-type="author" data-cat-key="' + escHtml(ac.key) + '" data-cat-label="' + escHtml(ac.label) + '">Tambi\u00e9n autor (' + aCnt + ')</button>';
} else if (ac.type === 'creator') {
if (aCnt > 0) crossBtns += '<button type="button" class="hm-mini-btn" data-cat-type="author" data-cat-key="' + escHtml(ac.key) + '" data-cat-label="' + escHtml(ac.label) + '">Solo letra (' + aCnt + ')</button>';
if (cCnt > 0) crossBtns += '<button type="button" class="hm-mini-btn" data-cat-type="composer" data-cat-key="' + escHtml(ac.key) + '" data-cat-label="' + escHtml(ac.label) + '">Solo m\u00fasica (' + cCnt + ')</button>';
}
}
var dirTargetMap = { topic: 'topics', tune: 'tunes', meter: 'meters', scripture: 'scripture', composer: 'composers', author: 'authors', creator: 'authors' };
var dirBtnMap = {
topic: 'Todos los temas',
tune: 'Todas las melod\u00edas',
meter: 'Todas las m\u00e9tricas',
scripture: '\u00cdndice de Escrituras',
composer: 'Todos los compositores',
author: 'Todos los autores',
creator: 'Todos los autores'
};
var dirTarget = dirTargetMap[ac.type] || 'tunes';
var dirBtnLbl = dirBtnMap[ac.type] || 'Ver \u00edndice';
catBannerHtml =
'<section class="hm-cat-banner">' +
'<div>' +
'<div class="hm-cat-kicker">' + kickerLbl + '</div>' +
'<h2 class="hm-cat-title">' + escHtml(ac.label) + '</h2>' +
'<div class="hm-cat-sub">' + subTxt + '</div>' +
'</div>' +
'<div class="hm-cat-actions">' +
crossBtns +
'<button type="button" class="hm-mini-btn" data-catdir="' + dirTarget + '">' + dirBtnLbl + '</button>' +
'<button type="button" class="hm-mini-btn is-on" id="hmBtnClearCat">Cerrar categor\u00eda</button>' +
'</div>' +
'</section>';
if (ac.type === 'author' || ac.type === 'composer' || ac.type === 'creator' || ac.type === 'tune') {
var catRepoKind = ac.type === 'tune' ? 'tunes' : 'authors';
var catLoaded = Boolean(appState.aboutRepo && appState.aboutRepo[catRepoKind]);
var catAboutEntry = catLoaded ? getAboutEntry(catRepoKind, ac.key) : null;
var firstCatMeta = null;
if (ac.type === 'tune' && filtered.length && appState.indexMap[filtered[0]]) {
firstCatMeta = { meter: appState.indexMap[filtered[0]].m || '' };
}
catAboutHtml = '<div id="hmCatAboutSlot">' +
renderAboutSectionHtml({ kind: ac.type, key: ac.key, entry: catAboutEntry, meta: firstCatMeta, isLoading: !catLoaded }) +
'</div>';
if (!catLoaded) {
pendingCatAbout = { repoKind: catRepoKind, catType: ac.type, catKey: ac.key, meta: firstCatMeta };
}
}
}
var superHtml = appState.activeCategory ? '' : (
'<div class="hm-supergroups">' +
SUPERGROUPS.map(function (sg) {
var active = appState.activeSuperGroup === sg.id;
return '<button type="button" class="hm-sg-btn' + (active ? ' is-active' : '') + '" data-sg="' + sg.id + '">' +
'<span class="hm-sg-title">' + escHtml(sg.title) + '</span>' +
'<span class="hm-sg-sub">' + escHtml(sg.sub) + '</span></button>';
}).join('') +
'</div>'
);
var secStripHtml = '';
if (!appState.activeCategory && appState.activeSuperGroup !== 'all') {
var sgObj = SUPERGROUPS.find(function (x) { return x.id === appState.activeSuperGroup; });
var secCounts = (appState.catIndex && appState.catIndex.sectionCounts) || {};
if (sgObj) {
secStripHtml =
'<div class="hm-sections-strip">' +
'<button type="button" class="hm-sec-pill' + (appState.activeSection === 'ALL' ? ' is-active' : '') + '" data-sec="ALL">Todas las secciones</button>' +
sgObj.sections.map(function (sec) {
var cnt = secCounts[sec] || 0;
return '<button type="button" class="hm-sec-pill' + (appState.activeSection === sec ? ' is-active' : '') + '" data-sec="' + escHtml(sec) + '">' + escHtml(sec) + ' (' + cnt + ')</button>';
}).join('') +
'</div>';
}
}
var favLookup = new Set(appState.favorites);
var plLookup = new Set(appState.playlist);
var activeScBookId = (appState.activeCategory && appState.activeCategory.type === 'scripture' && appState.catIndex)
? ((appState.catIndex.scripture.get(appState.activeCategory.key) || {}).bookId || null)
: null;
var pendingCardBible = null;
var slice = filtered.slice(0, appState.catalogLimit);
var cardsHtml = slice.map(function (k) {
var m = appState.indexMap[k];
var isFav = favLookup.has(k);
var inPl = plLookup.has(k);
var cInfo = appState.catIndex && appState.catIndex.byHymn.get(k);
var comfortHtml = '';
if (appState.vocalRange && coach && m.lo != null && m.hi != null) {
var sug = coach.suggestTransposition(m.lo, m.hi, appState.vocalRange);
if (sug) comfortHtml = '<span class="hm-hc-comfort">' + escHtml(sug.label) + '</span>';
}
var topicKey = cInfo ? cInfo.topicKey : normCatKey(m.s);
var topicCnt = getCategoryKeys('topic', topicKey).length;
var topicHtml = '<button type="button" class="hm-hc-tag hm-hc-tag-btn" data-cat-type="topic" data-cat-key="' + escHtml(topicKey) + '" data-cat-label="' + escHtml(m.s) + '" title="Ver los ' + topicCnt + ' himnos de ' + escHtml(m.s) + '">' + escHtml(m.s) + '</button>';
var metaBits = [];
if (m.tn) {
var tKey = cInfo ? cInfo.tuneKey : normCatKey(m.tn);
var tCnt = getCategoryKeys('tune', tKey).length;
var tTip = tCnt > 1 ? ('Ver los ' + tCnt + ' himnos con la melod\u00eda ' + m.tn) : ('Ver categor\u00eda de la melod\u00eda ' + m.tn);
metaBits.push('<button type="button" class="hm-meta-link hm-hc-tune" data-cat-type="tune" data-cat-key="' + escHtml(tKey) + '" data-cat-label="' + escHtml(m.tn) + '" title="' + escHtml(tTip) + '">' + escHtml(m.tn) + (tCnt > 1 ? ' <span class="hm-link-cnt">(' + tCnt + ')</span>' : '') + '</button>');
}
var meterLbl = (cInfo && cInfo.meterLabel) || m.m || '';
if (meterLbl) {
var mKey = cInfo ? cInfo.meterKey : normCatKey(meterLbl);
var mCnt = getCategoryKeys('meter', mKey).length;
var mTip = mCnt > 1 ? ('Ver los ' + mCnt + ' himnos con m\u00e9trica ' + meterLbl) : ('Ver categor\u00eda de m\u00e9trica ' + meterLbl);
metaBits.push('<button type="button" class="hm-meta-link" data-cat-type="meter" data-cat-key="' + escHtml(mKey) + '" data-cat-label="' + escHtml(meterLbl) + '" title="' + escHtml(mTip) + '">' + escHtml(meterLbl) + (mCnt > 1 ? ' <span class="hm-link-cnt">(' + mCnt + ')</span>' : '') + '</button>');
}
if (m.st) metaBits.push(m.st + ' estr.');
var creditsRowHtml = '';
if (cInfo && (cInfo.authors.length || cInfo.composers.length)) {
var pA = cInfo.authors[0] || null;
var pC = cInfo.composers[0] || null;
var parts = [];
if (pA && pC && pA.key === pC.key) {
var crCnt = getCategoryKeys('creator', pA.key).length;
parts.push('<span class="hm-hc-credit-item"><span class="hm-hc-credit-lbl">Letra y m\u00fasica:</span> <button type="button" class="hm-meta-link" data-cat-type="creator" data-cat-key="' + escHtml(pA.key) + '" data-cat-label="' + escHtml(pA.label) + '" title="Ver himnos de ' + escHtml(pA.label) + '">' + escHtml(pA.label) + (crCnt > 1 ? ' <span class="hm-link-cnt">(' + crCnt + ')</span>' : '') + '</button></span>');
} else {
if (pA) {
var aCntC = getCategoryKeys('author', pA.key).length;
parts.push('<span class="hm-hc-credit-item"><span class="hm-hc-credit-lbl">Letra:</span> <button type="button" class="hm-meta-link" data-cat-type="author" data-cat-key="' + escHtml(pA.key) + '" data-cat-label="' + escHtml(pA.label) + '" title="Ver himnos con letra de ' + escHtml(pA.label) + '">' + escHtml(pA.label) + (aCntC > 1 ? ' <span class="hm-link-cnt">(' + aCntC + ')</span>' : '') + '</button></span>');
}
if (pC) {
var cCntC = getCategoryKeys('composer', pC.key).length;
parts.push('<span class="hm-hc-credit-item"><span class="hm-hc-credit-lbl">M\u00fasica:</span> <button type="button" class="hm-meta-link" data-cat-type="composer" data-cat-key="' + escHtml(pC.key) + '" data-cat-label="' + escHtml(pC.label) + '" title="Ver himnos con m\u00fasica de ' + escHtml(pC.label) + '">' + escHtml(pC.label) + (cCntC > 1 ? ' <span class="hm-link-cnt">(' + cCntC + ')</span>' : '') + '</button></span>');
}
}
if (parts.length) creditsRowHtml = '<div class="hm-hc-credits">' + parts.join('') + '</div>';
}
var cardActiveRefIdx = (appState.openCardBible && appState.openCardBible.hymnKey === k) ? appState.openCardBible.refIdx : -1;
var scriptureRowHtml = '';
var cardBiblePanelHtml = '';
if (cInfo && cInfo.scriptureRefs && cInfo.scriptureRefs.length) {
scriptureRowHtml = '<div class="hm-hc-scripture"><span class="hm-hc-credit-lbl">Escritura:</span> ' + renderClickableScriptureHtml(k, cardActiveRefIdx, activeScBookId) + '</div>';
if (cardActiveRefIdx >= 0 && cInfo.scriptureRefs[cardActiveRefIdx]) {
var slotId = 'hmCardBibleBody-' + k;
cardBiblePanelHtml = buildBiblePanelShellHtml(cInfo.scriptureRefs[cardActiveRefIdx], slotId);
pendingCardBible = { slotId: slotId, refObj: cInfo.scriptureRefs[cardActiveRefIdx] };
}
}
return '<article class="hm-hymn-card" data-open-hymn="' + k + '">' +
'<div class="hm-hc-top">' +
'<div class="hm-hc-title-wrap"><span class="hm-hc-num">' + k + '</span><h3 class="hm-hc-title">' + escHtml(m.t) + '</h3></div>' +
'<div class="hm-hc-actions">' +
'<button type="button" class="hm-mini-btn hm-fav-btn' + (isFav ? ' is-on' : '') + '" data-fav="' + k + '" title="' + (isFav ? 'Quitar de favoritos' : 'Marcar como favorito') + '" aria-label="' + (isFav ? 'Quitar de favoritos' : 'Marcar como favorito') + '" aria-pressed="' + (isFav ? 'true' : 'false') + '">' + heartSvg(isFav) + '</button>' +
'<button type="button" class="hm-mini-btn' + (inPl ? ' is-on' : '') + '" data-pl="' + k + '" title="Agregar a Lista del Culto">' + (inPl ? 'En Lista' : '+ Lista') + '</button>' +
'</div>' +
'</div>' +
(m.fl ? '<div class="hm-hc-inc">\u201c' + escHtml(m.fl) + '\u201d</div>' : '') +
'<div class="hm-hc-foot">' +
topicHtml +
'<span>' + metaBits.join(' \u00b7 ') + '</span>' +
comfortHtml +
'</div>' +
creditsRowHtml +
scriptureRowHtml +
cardBiblePanelHtml +
'</article>';
}).join('');
if (!cardsHtml) {
cardsHtml = '<div style="padding:24px;text-align:center;color:var(--hm-muted);">No se encontraron himnos con este filtro.</div>';
}
var moreHtml = filtered.length > appState.catalogLimit
? '<div class="hm-more-wrap"><button type="button" class="hm-chip is-active" id="hmBtnShowMore">Mostrar m\u00e1s (' + (filtered.length - appState.catalogLimit) + ' restantes)</button></div>'
: '';
mainBodyHtml =
catBannerHtml +
catAboutHtml +
superHtml +
secStripHtml +
'<div class="hm-catalog-meta"><span>Mostrando ' + slice.length + ' de ' + filtered.length + ' himnos</span>' +
'<div class="hm-catalog-meta-tools">' +
'<button type="button" class="hm-mini-btn' + (appState.hymnLutheran === 'lutheran' ? ' is-on' : '') + '" data-hymn-luth="lutheran">Luteranos</button>' +
'<button type="button" class="hm-mini-btn' + (appState.hymnLutheran === 'non_lutheran' ? ' is-on' : '') + '" data-hymn-luth="non_lutheran">No luteranos</button>' +
(appState.activeCategory || appState.activeSection !== 'ALL' || appState.activeSuperGroup !== 'all' || appState.hymnLutheran !== 'all' || appState.query
? '<button type="button" class="hm-mini-btn" id="hmBtnResetFilters">Restablecer filtros</button>' : '') +
'</div>' +
'</div>' +
'<div class="hm-card-grid">' + cardsHtml + '</div>' +
moreHtml;
}
var noDirNoCat = !appState.catDirMode && !appState.activeCategory;
_catalogDynamic.innerHTML =
jumpBannerHtml +
hodHtml +
'<div class="hm-filter-row">' +
'<button type="button" class="hm-chip' + (noDirNoCat && appState.listMode === 'all' ? ' is-active' : '') + '" data-listmode="all">Todos (' + appState.allKeys.length + ')</button>' +
'<button type="button" class="hm-chip' + (noDirNoCat && appState.listMode === 'favs' ? ' is-active' : '') + '" data-listmode="favs">' + heartSvg(noDirNoCat && appState.listMode === 'favs') + ' Favoritos (' + appState.favorites.length + ')</button>' +
'<button type="button" class="hm-chip' + (noDirNoCat && appState.listMode === 'recents' ? ' is-active' : '') + '" data-listmode="recents">Recientes (' + appState.recents.length + ')</button>' +
'<button type="button" class="hm-chip' + (appState.catDirMode === 'topics' || (appState.activeCategory && appState.activeCategory.type === 'topic') ? ' is-active' : '') + '" data-catdir="topics">Temas</button>' +
'<button type="button" class="hm-chip' + (appState.catDirMode === 'tunes' || (appState.activeCategory && appState.activeCategory.type === 'tune') ? ' is-active' : '') + '" data-catdir="tunes">Melod\u00edas</button>' +
'<button type="button" class="hm-chip' + (appState.catDirMode === 'meters' || (appState.activeCategory && appState.activeCategory.type === 'meter') ? ' is-active' : '') + '" data-catdir="meters">M\u00e9tricas</button>' +
'<button type="button" class="hm-chip' + (appState.catDirMode === 'authors' || (appState.activeCategory && (appState.activeCategory.type === 'author' || appState.activeCategory.type === 'creator')) ? ' is-active' : '') + '" data-catdir="authors">Autores</button>' +
'<button type="button" class="hm-chip' + (appState.catDirMode === 'composers' || (appState.activeCategory && appState.activeCategory.type === 'composer') ? ' is-active' : '') + '" data-catdir="composers">Compositores</button>' +
'<button type="button" class="hm-chip' + (appState.catDirMode === 'scripture' || (appState.activeCategory && appState.activeCategory.type === 'scripture') ? ' is-active' : '') + '" data-catdir="scripture">Escritura</button>' +
'</div>' +
mainBodyHtml;
if (pendingCatAbout) {
(function (req) {
ensureAboutLoaded(req.repoKind).then(function () {
if (!appState.activeCategory || appState.activeCategory.type !== req.catType || appState.activeCategory.key !== req.catKey) return;
var slot = document.getElementById('hmCatAboutSlot');
if (!slot) return;
slot.innerHTML = renderAboutSectionHtml({
kind: req.catType,
key: req.catKey,
entry: getAboutEntry(req.repoKind, req.catKey),
meta: req.meta,
isLoading: false
});
});
})(pendingCatAbout);
}
if (pendingCardBible) {
var cbEl = document.getElementById(pendingCardBible.slotId);
if (cbEl) loadBibleIntoSlot(cbEl, pendingCardBible.refObj);
}
}
/* ===================================================================
   LIST PLAYER ("Mi Lista") + PHONE SYNC
   Modes: 'continuous' = auto-advance to the next hymn;
          'step'       = play one hymn, then wait for the user.
   Sync: the host broadcasts position over a PeerJS (WebRTC) data
   channel keyed by a short spoken code; followers adopt the same
   playlist and track silently (followMuted: piano gain = 0).
   =================================================================== */
var SYNC_ALPHABET = '0123456789ABCDEFGHJKMNPQRSTVWXYZ';
var PEERJS_URL = 'https://cdn.jsdelivr.net/npm/peerjs@1.5.4/dist/peerjs.min.js';
var QRGEN_URL = 'https://cdnjs.cloudflare.com/ajax/libs/qrcode-generator/1.4.4/qrcode.min.js';
var MQTT_LIB_URL = 'https://cdn.jsdelivr.net/npm/paho-mqtt@1.1.0/paho-mqtt.min.js';
var MQTT_BROKERS = [
{ host: 'broker.emqx.io', port: 8084, path: '/mqtt', useSSL: true },
{ host: 'broker.hivemq.com', port: 8884, path: '/mqtt', useSSL: true }
];
function normalizeSyncCode(raw) {
var c = String(raw || '').toUpperCase().replace(/[^0-9A-Z]/g, '');
c = c.replace(/O/g, '0').replace(/[IL]/g, '1').replace(/U/g, 'V');
return c.slice(0, 6);
}
function formatSyncCode(code) {
var c = normalizeSyncCode(code);
return c.length > 3 ? c.slice(0, 3) + '-' + c.slice(3) : c;
}
function generateSyncCode() {
var s = '';
for (var i = 0; i < 6; i++) s += SYNC_ALPHABET.charAt(Math.floor(Math.random() * SYNC_ALPHABET.length));
return s;
}
function syncPeerId(code) {
return 'cantata-hl1-' + normalizeSyncCode(code).toLowerCase();
}
var syncState = {
role: null,
code: '',
peer: null,
conns: [],
conn: null,
seq: 0,
lastSentAt: 0,
status: '',
statusType: '',
reconnects: 0,
hostEnded: false,
transport: null,
mqttClient: null,
mqttTopic: '',
mqttFollowers: [],
lastSyncMsgAt: 0,
joinStartedAt: 0
};
var _syncHeartbeatStarted = false;
function setSyncStatus(msg, type) {
syncState.status = msg || '';
syncState.statusType = type || '';
var el = document.getElementById('hmSyncStatus');
if (el) {
el.textContent = syncState.status;
el.className = 'hm-sync-status' + (type ? ' is-' + type : '');
}
syncPlaylistPlayerUi();
}
function renderSyncPanel() {
var host = document.getElementById('hmSyncPanel');
if (host) host.innerHTML = syncPanelHtml();
renderSyncQr();
}
function getSyncQrUrl() {
/* Minimal join URL for the QR: only the session code — sparse enough
   to scan easily. The playlist itself transfers over the PeerJS
   connection right after joining (see applySyncState). */
try {
var u = new URL(window.location.href);
u.hash = '';
u.searchParams.set('sync', normalizeSyncCode(syncState.code));
u.searchParams.delete('himno');
u.searchParams.delete('vista');
u.searchParams.delete('lista');
return u.toString();
} catch (_) {
return window.location.href;
}
}
function ensureQrLibLoaded() {
if (typeof window.qrcode === 'function') return Promise.resolve(window.qrcode);
var shared = window.__LSB_QRGEN_SHARED__ || (window.__LSB_QRGEN_SHARED__ = { promise: null });
if (shared.promise) return shared.promise;
shared.promise = new Promise(function (resolve, reject) {
var finishReject = function (err) {
shared.promise = null;
reject(err || new Error('QR lib no disponible'));
};
var onReady = function () {
if (typeof window.qrcode === 'function') resolve(window.qrcode);
else finishReject(new Error('QR lib no respondi\u00f3'));
};
var existing = document.querySelector('script[data-hm-qrgen="1"]');
if (existing) {
existing.addEventListener('load', onReady);
existing.addEventListener('error', function () { finishReject(new Error('No se pudo cargar QR lib')); });
if (typeof window.qrcode === 'function') onReady();
return;
}
var sc = document.createElement('script');
sc.src = QRGEN_URL;
sc.async = true;
sc.setAttribute('data-hm-qrgen', '1');
sc.onload = onReady;
sc.onerror = function () { finishReject(new Error('No se pudo cargar QR lib')); };
document.head.appendChild(sc);
});
return shared.promise;
}
function renderSyncQr() {
if (syncState.role !== 'host') return;
var canvas = document.getElementById('hmSyncQr');
var wrap = document.getElementById('hmSyncQrWrap');
if (!canvas || !wrap) return;
var url = getSyncQrUrl();
if (canvas.getAttribute('data-qr-url') === url && canvas.getAttribute('data-qr-drawn') === '1') {
wrap.hidden = false;
return;
}
ensureQrLibLoaded().then(function (makeQr) {
if (syncState.role !== 'host') return;
var canvas2 = document.getElementById('hmSyncQr');
var wrap2 = document.getElementById('hmSyncQrWrap');
var fb2 = document.getElementById('hmSyncQrFallback');
if (!canvas2 || !wrap2) return;
if (canvas2.getAttribute('data-qr-url') === url && canvas2.getAttribute('data-qr-drawn') === '1') {
wrap2.hidden = false;
return;
}
try {
var qr = makeQr(0, 'M');
qr.addData(url);
qr.make();
var count = qr.getModuleCount();
var quiet = 2;
var total = count + quiet * 2;
var px = Math.max(3, Math.floor(360 / total));
var size = total * px;
canvas2.width = size;
canvas2.height = size;
var g = canvas2.getContext('2d');
if (!g) throw new Error('canvas 2d no disponible');
g.fillStyle = '#ffffff';
g.fillRect(0, 0, size, size);
g.fillStyle = '#111111';
for (var r = 0; r < count; r++) {
for (var c = 0; c < count; c++) {
if (qr.isDark(r, c)) g.fillRect((c + quiet) * px, (r + quiet) * px, px, px);
}
}
canvas2.setAttribute('data-qr-url', url);
canvas2.setAttribute('data-qr-drawn', '1');
wrap2.hidden = false;
if (fb2) fb2.hidden = true;
} catch (_) {
wrap2.hidden = true;
if (fb2) fb2.hidden = false;
}
}).catch(function () {
var wrap3 = document.getElementById('hmSyncQrWrap');
var fb3 = document.getElementById('hmSyncQrFallback');
if (wrap3) wrap3.hidden = true;
if (fb3) fb3.hidden = false;
});
}
function updateSyncUrlParam(code) {
try {
var u = new URL(window.location.href);
if (code) u.searchParams.set('sync', normalizeSyncCode(code));
else u.searchParams.delete('sync');
window.history.replaceState(null, '', u.toString());
} catch (_) {}
}
function getSyncJoinUrl() {
try {
var u = new URL(window.location.href);
u.hash = '';
u.searchParams.set('sync', normalizeSyncCode(syncState.code));
u.searchParams.delete('himno');
u.searchParams.delete('vista');
if (appState.playlist.length) u.searchParams.set('lista', appState.playlist.join(','));
return u.toString();
} catch (_) {
return window.location.href;
}
}
function playlistPlayerHtml() {
var mode = appState.playlistMode;
return '<div class="hm-pl-player" id="hmPlPlayer">' +
'<div style="display:flex;flex-wrap:wrap;gap:6px;align-items:center;justify-content:space-between;">' +
'<div style="display:flex;gap:6px;flex-wrap:wrap;" role="group" aria-label="Modo de reproducci\u00f3n de la lista">' +
'<button type="button" class="hm-chip' + (mode === 'step' ? ' is-active' : '') + '" data-pl-mode="step" title="Termina cada himno y espera que pulses Siguiente">Una a una</button>' +
'<button type="button" class="hm-chip' + (mode === 'continuous' ? ' is-active' : '') + '" data-pl-mode="continuous" title="Pasa autom\u00e1ticamente al siguiente himno">Lista continua</button>' +
'</div>' +
'<span style="font-size:11px;color:var(--hm-muted);">' + (appState.followMuted ? 'Siguiendo \u00b7 sin piano' : 'Reproductor de la lista') + '</span>' +
'</div>' +
'<div class="hm-pl-transport">' +
'<button type="button" class="hm-tab-btn" id="hmPlPrev" title="Himno anterior de la lista">\u2039 Anterior</button>' +
'<button type="button" class="hm-tab-btn is-active" id="hmPlPlayPause">\u25b6 Reproducir lista</button>' +
'<button type="button" class="hm-tab-btn" id="hmPlNext" title="Himno siguiente de la lista">Siguiente \u203a</button>' +
'<button type="button" class="hm-chip" id="hmPlStop" title="Detener la lista">\u25a0 Detener</button>' +
'</div>' +
'<div class="hm-pl-now" id="hmPlNow"></div>' +
'</div>';
}
function syncPanelHtml() {
var statusHtml = '<div class="hm-sync-status' + (syncState.statusType ? ' is-' + syncState.statusType : '') + '" id="hmSyncStatus">' + escHtml(syncState.status || '') + '</div>';
if (syncState.role === 'host') {
var openCount = 0;
if (syncState.transport === 'mqtt') {
openCount = syncState.mqttFollowers.length;
} else {
syncState.conns.forEach(function (c) { if (c && c.open) openCount++; });
}
return '<h3>Sincronizar tel\u00e9fonos</h3>' +
'<p style="font-size:12.5px;color:var(--hm-muted);margin:4px 0 0;">Muestra el c\u00f3digo QR o comparte el c\u00f3digo en voz alta con las personas en este evento. Al unirse recibir\u00e1n esta lista y seguir\u00e1n la m\u00fasica en silencio: el piano de sus tel\u00e9fonos estar\u00e1 silenciado.</p>' +
'<div class="hm-sync-code">' + escHtml(formatSyncCode(syncState.code)) + '</div>' +
'<div class="hm-sync-qr-wrap" id="hmSyncQrWrap" hidden>' +
'<canvas class="hm-sync-qr" id="hmSyncQr" width="148" height="148" role="img" aria-label="C\u00f3digo QR para unirse a la sesi\u00f3n"></canvas>' +
'<div class="hm-sync-qr-cap"><b>Escanea para unirte</b><br>o escribe el c\u00f3digo de arriba</div>' +
'</div>' +
'<div class="hm-sync-qr-fallback" id="hmSyncQrFallback" hidden>QR no disponible: comparte el c\u00f3digo o el enlace de abajo.</div>' +
'<div style="display:flex;gap:6px;flex-wrap:wrap;justify-content:center;">' +
'<button type="button" class="hm-chip" id="hmSyncCopyLink">Copiar enlace de invitaci\u00f3n</button>' +
'<button type="button" class="hm-chip" id="hmSyncLeave">Terminar sesi\u00f3n</button>' +
'</div>' +
'<div class="hm-sync-status" style="text-align:center;">' + (openCount ? (openCount + (openCount === 1 ? ' tel\u00e9fono siguiendo' : ' tel\u00e9fonos siguiendo')) : 'Esperando que se unan\u2026') + '</div>' +
statusHtml;
}
if (syncState.role === 'follower' || syncState.role === 'joining') {
return '<h3>Sincronizar tel\u00e9fonos</h3>' +
'<p style="font-size:12.5px;color:var(--hm-muted);margin:4px 0 0;">Est\u00e1s siguiendo al anfitri\u00f3n con el c\u00f3digo <b>' + escHtml(formatSyncCode(syncState.code)) + '</b>. La lista y la posici\u00f3n se actualizan solas y el piano de tu tel\u00e9fono est\u00e1 silenciado para seguir la m\u00fasica en el servicio. Si la pantalla no avanza, toca una vez la pantalla.</p>' +
'<div style="display:flex;gap:6px;flex-wrap:wrap;margin-top:8px;">' +
'<button type="button" class="hm-chip" id="hmSyncLeave">Dejar de seguir</button>' +
'</div>' +
statusHtml;
}
return '<h3>Sincronizar tel\u00e9fonos</h3>' +
'<p style="font-size:12.5px;color:var(--hm-muted);margin:4px 0 0;">Crea un c\u00f3digo y comp\u00e1rtelo con quienes est\u00e9n en el mismo evento, o escribe aqu\u00ed el c\u00f3digo que te compartieron. Todos ver\u00e1n la misma lista y la posici\u00f3n actual; en los tel\u00e9fonos que siguen, el piano estar\u00e1 silenciado.</p>' +
'<div style="display:flex;gap:6px;flex-wrap:wrap;align-items:center;margin-top:8px;">' +
'<button type="button" class="hm-tab-btn is-active" id="hmSyncCreate">Crear c\u00f3digo</button>' +
'<input class="hm-sync-input" id="hmSyncCodeInput" maxlength="9" autocomplete="off" autocapitalize="characters" spellcheck="false" placeholder="C\u00d3DIGO" aria-label="C\u00f3digo de sesi\u00f3n">' +
'<button type="button" class="hm-tab-btn" id="hmSyncJoin">Unirme</button>' +
'</div>' +
statusHtml +
'<p style="font-size:11.5px;color:var(--hm-muted);margin:6px 0 0;">Necesitas conexi\u00f3n a internet. Cualquiera con el c\u00f3digo puede seguir esta sesi\u00f3n; crea uno nuevo para cada evento.</p>';
}
function currentPlaylistIdx() {
if (appState.plIdx >= 0 && appState.plIdx < appState.playlist.length) return appState.plIdx;
return appState.playlist.indexOf(String(appState.hymnKey));
}
function syncPlaylistPlayerUi() {
try {
var modeBtns = document.querySelectorAll('[data-pl-mode]');
for (var mi = 0; mi < modeBtns.length; mi++) {
var bm = modeBtns[mi];
bm.classList.toggle('is-active', bm.getAttribute('data-pl-mode') === appState.playlistMode);
}
var idx = currentPlaylistIdx();
var playing = isPlaying() || appState.isCountingIn || appState.isLoadingSamples;
var playBtn = document.getElementById('hmPlPlayPause');
if (playBtn) {
if (playing) playBtn.textContent = '\u275a\u275a Pausar';
else if (appState.plAwaitNext) playBtn.textContent = '\u25b6 Siguiente himno';
else if (appState.plActive) playBtn.textContent = '\u25b6 Reproducir';
else playBtn.textContent = '\u25b6 Reproducir lista';
}
var prevBtn = document.getElementById('hmPlPrev');
if (prevBtn) prevBtn.disabled = !(idx > 0);
var nextBtn = document.getElementById('hmPlNext');
if (nextBtn) nextBtn.disabled = !(idx >= 0 && idx + 1 < appState.playlist.length);
var nowEl = document.getElementById('hmPlNow');
if (nowEl) {
if (!appState.playlist.length) {
nowEl.textContent = 'Tu lista est\u00e1 vac\u00eda.';
} else if (syncState.role === 'joining') {
nowEl.innerHTML = '<b>Conectando con el anfitri\u00f3n\u2026</b> \u00b7 c\u00f3digo ' + escHtml(formatSyncCode(syncState.code)) + (syncState.status ? ' \u00b7 ' + escHtml(syncState.status) : '');
} else if (appState.followMuted) {
nowEl.innerHTML = '<b>Siguiendo al anfitri\u00f3n</b> \u00b7 piano silenciado' + (idx >= 0 ? ' \u00b7 Himno ' + escHtml(appState.playlist[idx]) + ' (' + (idx + 1) + ' de ' + appState.playlist.length + ')' : '');
} else if (syncState.statusType === 'err' && syncState.status && syncState.role === null) {
nowEl.innerHTML = '<span style="color:var(--hm-rubric);font-weight:600;">' + escHtml(syncState.status) + '</span>';
} else if (appState.plAwaitNext && idx >= 0 && idx + 1 < appState.playlist.length) {
var nk = String(appState.playlist[idx + 1]);
var nm = appState.indexMap ? appState.indexMap[nk] : null;
nowEl.innerHTML = 'Una a una \u00b7 listo el siguiente: <b>' + nk + (nm ? ' \u00b7 ' + escHtml(nm.t) : '') + '</b>';
} else if (idx >= 0) {
var ck = String(appState.playlist[idx]);
var cm = appState.indexMap ? appState.indexMap[ck] : null;
nowEl.innerHTML = (playing ? 'Sonando: ' : 'En pausa: ') + '<b>Himno ' + ck + (cm ? ' \u00b7 ' + escHtml(cm.t) : '') + '</b> \u00b7 ' + (idx + 1) + ' de ' + appState.playlist.length + (appState.playlistMode === 'step' ? ' \u00b7 Una a una' : ' \u00b7 Lista continua');
} else {
nowEl.textContent = appState.playlist.length + (appState.playlist.length === 1 ? ' himno en la lista.' : ' himnos en la lista.');
}
}
var rows = document.querySelectorAll('[data-pl-row]');
for (var ri = 0; ri < rows.length; ri++) {
var rIdx = Number(rows[ri].getAttribute('data-pl-row'));
rows[ri].classList.toggle('is-current', rIdx === idx && (appState.plActive || appState.followMuted || playing));
rows[ri].classList.toggle('is-done', appState.plActive && idx >= 0 && rIdx < idx);
}
if (els && els.btnNextHymn) {
var showNext = appState.plActive && idx >= 0 && idx + 1 < appState.playlist.length && syncState.role !== 'follower';
els.btnNextHymn.hidden = !showNext;
if (showNext) els.btnNextHymn.textContent = 'Siguiente himno ' + String(appState.playlist[idx + 1]) + ' \u203a';
}
} catch (_) {}
}
function setPlaylistMode(mode) {
if (syncState.role === 'follower') {
setSyncStatus('Est\u00e1s siguiendo al anfitri\u00f3n: el modo lo controla su tel\u00e9fono.', 'err');
renderSyncPanel();
return;
}
appState.playlistMode = mode === 'step' ? 'step' : 'continuous';
persist();
syncPlaylistPlayerUi();
broadcastSync(true);
}
function startPlaylistPlayback(startIdx) {
if (syncState.role === 'follower') {
setSyncStatus('Est\u00e1s siguiendo al anfitri\u00f3n: tu piano est\u00e1 silenciado y no puedes controlar la reproducci\u00f3n.', 'err');
renderSyncPanel();
return Promise.resolve(false);
}
if (!appState.playlist.length) return Promise.resolve(false);
var idx = Math.max(0, Math.min(appState.playlist.length - 1, Number(startIdx) || 0));
return playPlaylistIndex(idx);
}
function playPlaylistIndex(idx) {
if (idx < 0 || idx >= appState.playlist.length) return Promise.resolve(false);
if (appState.plTimer) { clearTimeout(appState.plTimer); appState.plTimer = null; }
var myToken = ++appState.plToken;
appState.plActive = true;
appState.plIdx = idx;
appState.plAwaitNext = false;
var k = String(appState.playlist[idx]);
syncPlaylistPlayerUi();
return openHymn(k, false, { keepQueue: true }).then(function () {
if (myToken !== appState.plToken || !appState.plActive) return false;
if (String(appState.hymnKey) !== k || !appState.activeHymnDef || !appState.compiled) return false;
if (idx + 1 < appState.playlist.length) {
ensureHymnLoaded(String(appState.playlist[idx + 1])).catch(function () {});
}
startPlayback('auto');
syncPlaylistPlayerUi();
broadcastSync(true);
return true;
}).catch(function () { return false; });
}
function playlistStepHymn(dir) {
if (syncState.role === 'follower') return;
var idx = currentPlaylistIdx();
var ni = (idx < 0 ? (dir > 0 ? 0 : appState.playlist.length - 1) : idx + dir);
if (ni < 0 || ni >= appState.playlist.length) return;
playPlaylistIndex(ni);
}
function togglePlaylistPlayback() {
if (syncState.role === 'follower') {
setSyncStatus('Est\u00e1s siguiendo al anfitri\u00f3n: tu piano est\u00e1 silenciado y no puedes controlar la reproducci\u00f3n.', 'err');
renderSyncPanel();
return;
}
if (isPlaying() || appState.isCountingIn || appState.isLoadingSamples) {
stopPlayback(false);
syncPlaylistPlayerUi();
return;
}
if (appState.plAwaitNext && appState.plIdx + 1 < appState.playlist.length) {
playPlaylistIndex(appState.plIdx + 1);
return;
}
if (appState.plActive && appState.activeHymnDef && appState.compiled && String(appState.plIdx >= 0 ? appState.playlist[appState.plIdx] : '') === String(appState.hymnKey)) {
startPlayback('auto');
syncPlaylistPlayerUi();
return;
}
var startIdx = appState.plActive && appState.plIdx >= 0 ? appState.plIdx : 0;
startPlaylistPlayback(startIdx);
}
function stopPlaylistPlayback() {
appState.plActive = false;
appState.plAwaitNext = false;
appState.plIdx = -1;
appState.plToken++;
if (appState.plTimer) { clearTimeout(appState.plTimer); appState.plTimer = null; }
if (isPlaying() || appState.isCountingIn || appState.isLoadingSamples) stopPlayback(true);
syncPlaylistPlayerUi();
broadcastSync(true);
}
function handlePlaylistHymnEnded() {
if (!appState.plActive && !appState.followMuted) return false;
if (appState.loopPhrase || appState.echoMode || appState.waitMode) return false;
var idx = currentPlaylistIdx();
if (idx < 0) return false;
appState.plIdx = idx;
var hasNext = idx + 1 < appState.playlist.length;
if (appState.playlistMode === 'step') {
appState.plAwaitNext = hasNext;
stopPlayback(true);
if (hasNext) {
appState.plActive = true;
els.orbCaption.textContent = 'Siguiente: Himno ' + String(appState.playlist[idx + 1]) + ' \u00b7 pulsa \u25b6 para continuar una a una';
} else {
appState.plActive = false;
appState.plIdx = -1;
els.orbCaption.textContent = 'Lista completada';
}
syncPlaylistPlayerUi();
broadcastSync(true);
return true;
}
stopPlayback(true);
if (!hasNext) {
appState.plActive = false;
appState.plAwaitNext = false;
appState.plIdx = -1;
els.orbCaption.textContent = 'Lista completada';
syncPlaylistPlayerUi();
broadcastSync(true);
return true;
}
var nextIdx = idx + 1;
els.orbCaption.textContent = 'Siguiente himno ' + String(appState.playlist[nextIdx]) + '\u2026';
syncPlaylistPlayerUi();
broadcastSync(true);
if (appState.plTimer) clearTimeout(appState.plTimer);
appState.plTimer = setTimeout(function () {
appState.plTimer = null;
if (appState.plActive || appState.followMuted) playPlaylistIndex(nextIdx);
}, 1600);
return true;
}
function ensurePeerJsLoaded() {
if (window.Peer) return Promise.resolve(window.Peer);
var shared = window.__LSB_PEERJS_SHARED__ || (window.__LSB_PEERJS_SHARED__ = { promise: null });
if (shared.promise) return shared.promise;
shared.promise = new Promise(function (resolve, reject) {
var finishReject = function (err) {
shared.promise = null;
reject(err || new Error('PeerJS no disponible'));
};
var existing = document.querySelector('script[data-hm-peerjs="1"]');
var onReady = function () {
if (window.Peer) resolve(window.Peer);
else finishReject(new Error('PeerJS no respondi\u00f3'));
};
if (existing) {
existing.addEventListener('load', onReady);
existing.addEventListener('error', function () { finishReject(new Error('No se pudo cargar PeerJS')); });
if (window.Peer) onReady();
return;
}
var sc = document.createElement('script');
sc.src = PEERJS_URL;
sc.async = true;
sc.setAttribute('data-hm-peerjs', '1');
sc.onload = onReady;
sc.onerror = function () { finishReject(new Error('No se pudo cargar PeerJS')); };
document.head.appendChild(sc);
});
return shared.promise;
}
function buildSyncState() {
var idx = currentPlaylistIdx();
var pulse = appState.cursorPulse || 0;
try {
var ctx = audio && audio.getAudioContext ? audio.getAudioContext() : null;
if (isPlaying() && ctx && appState.compiled) {
pulse = Math.max(0, audioTimeToPulse(audio.getVisualAudioTime(ctx), getCurrentBpm()));
}
} catch (_) {}
return {
t: 'state',
version: 1,
seq: ++syncState.seq,
code: syncState.code,
playlist: appState.playlist.slice(),
plIdx: idx,
plActive: !!appState.plActive,
plAwaitNext: !!appState.plAwaitNext,
playlistMode: appState.playlistMode,
hymnKey: String(appState.hymnKey),
stanzaIdx: appState.stanzaIdx,
phraseIdx: appState.phraseIdx,
pulse: Math.round(pulse * 100) / 100,
totalPulses: appState.compiled ? appState.compiled.totalPulses : 0,
playing: isPlaying() || appState.isCountingIn || appState.isLoadingSamples,
bpm: getCurrentBpm(),
transpose: getCurrentTranspose(),
sentAt: Date.now()
};
}
function broadcastSync(force) {
if (syncState.role !== 'host') return;
if (syncState.transport !== 'mqtt' && !syncState.peer) return;
var now = Date.now();
if (!force && now - syncState.lastSentAt < 800) return;
syncState.lastSentAt = now;
var msg = buildSyncState();
if (syncState.transport === 'mqtt') {
publishMqtt(msg, true);
return;
}
syncState.conns.forEach(function (c) {
if (c && c.open) {
try { c.send(msg); } catch (_) {}
}
});
}
function startSyncHeartbeat() {
if (_syncHeartbeatStarted) return;
_syncHeartbeatStarted = true;
setInterval(function () {
if (syncState.role === 'host') {
broadcastSync(false);
} else if (syncState.role === 'follower' && syncState.lastSyncMsgAt && Date.now() - syncState.lastSyncMsgAt > 7000) {
scheduleFollowerReconnect();
} else if (syncState.role === 'joining' && syncState.joinStartedAt && Date.now() - syncState.joinStartedAt > 30000) {
scheduleFollowerReconnect();
}
}, 900);
}
function mqttTopicForCode(code) {
return 'cantata-hl1-sync-v1/' + normalizeSyncCode(code);
}
function publishMqtt(obj, retain) {
var client = syncState.mqttClient;
if (!client || !syncState.mqttTopic) return false;
try {
if (typeof client.isConnected === 'function' && !client.isConnected()) return false;
client.send(syncState.mqttTopic, JSON.stringify(obj), 0, retain ? true : false);
return true;
} catch (_) {
return false;
}
}
function handleMqttMessage(client, message) {
if (syncState.mqttClient !== client) return;
var payload = message && message.payloadString;
if (!payload) return;
var msg = null;
try { msg = JSON.parse(payload); } catch (_) { return; }
if (!msg || typeof msg !== 'object') return;
if (msg.t === 'hello') {
if (syncState.role === 'host' && msg.from && syncState.mqttFollowers.indexOf(msg.from) === -1) {
syncState.mqttFollowers.push(msg.from);
renderSyncPanel();
}
return;
}
applySyncState(msg);
}
function handleMqttConnectionLost(client) {
if (syncState.mqttClient !== client) return;
if (syncState.role === 'host' && syncState.transport === 'mqtt') {
syncState.mqttClient = null;
setSyncStatus('Conexi\u00f3n perdida. Reconectando\u2026', 'err');
renderSyncPanel();
setTimeout(function () {
if (syncState.role !== 'host' || syncState.transport !== 'mqtt') return;
connectMqttClient(function (nc) {
if (syncState.role !== 'host') {
try { nc.disconnect(); } catch (_) {}
return;
}
syncState.mqttClient = nc;
try { nc.subscribe(syncState.mqttTopic, { qos: 0 }); } catch (_) {}
broadcastSync(true);
setSyncStatus('Reconectado.', 'ok');
renderSyncPanel();
}, function () {
setSyncStatus('Sin conexi\u00f3n con el servidor de sincronizaci\u00f3n.', 'err');
renderSyncPanel();
});
}, 2500);
return;
}
if (syncState.role === 'follower' || syncState.role === 'joining') {
scheduleFollowerReconnect();
}
}
function ensureMqttLoaded() {
if (window.Paho && window.Paho.Client) return Promise.resolve(window.Paho);
var shared = window.__LSB_MQTT_SHARED__ || (window.__LSB_MQTT_SHARED__ = { promise: null });
if (shared.promise) return shared.promise;
shared.promise = new Promise(function (resolve, reject) {
var finishReject = function (err) {
shared.promise = null;
reject(err || new Error('MQTT lib no disponible'));
};
var onReady = function () {
if (window.Paho && window.Paho.Client) resolve(window.Paho);
else finishReject(new Error('MQTT lib no respondi\u00f3'));
};
var existing = document.querySelector('script[data-hm-mqtt="1"]');
if (existing) {
existing.addEventListener('load', onReady);
existing.addEventListener('error', function () { finishReject(new Error('No se pudo cargar MQTT lib')); });
if (window.Paho && window.Paho.Client) onReady();
return;
}
var sc = document.createElement('script');
sc.src = MQTT_LIB_URL;
sc.async = true;
sc.setAttribute('data-hm-mqtt', '1');
sc.onload = onReady;
sc.onerror = function () { finishReject(new Error('No se pudo cargar MQTT lib')); };
document.head.appendChild(sc);
});
return shared.promise;
}
function connectMqttClient(onSuccess, onFailure) {
var settled = false;
var fail = function (err) {
if (settled) return;
settled = true;
onFailure(err || new Error('MQTT no disponible'));
};
ensureMqttLoaded().then(function (Paho) {
var idx = 0;
function attempt() {
if (settled) return;
if (idx >= MQTT_BROKERS.length) {
fail(new Error('MQTT brokers inalcanzables'));
return;
}
var b = MQTT_BROKERS[idx++];
var cid = 'cantata-' + Math.random().toString(36).slice(2, 10) + Date.now().toString(36);
var client = null;
try {
client = new Paho.Client(b.host, b.port, b.path, cid);
} catch (_) {
attempt();
return;
}
client.onConnectionLost = function () {
handleMqttConnectionLost(client);
};
client.onMessageArrived = function (message) {
handleMqttMessage(client, message);
};
try {
client.connect({
timeout: 10,
useSSL: b.useSSL,
cleanSession: true,
reconnect: false,
keepAliveInterval: 60,
onSuccess: function () {
if (settled) return;
settled = true;
onSuccess(client, cid);
},
onFailure: function () {
try { client.disconnect(); } catch (_) {}
attempt();
}
});
} catch (_) {
attempt();
}
}
attempt();
}).catch(function (err) {
fail(err);
});
}
function handleHostConnection(conn) {
if (syncState.conns.indexOf(conn) === -1) syncState.conns.push(conn);
var drop = function () {
var i = syncState.conns.indexOf(conn);
if (i !== -1) syncState.conns.splice(i, 1);
renderSyncPanel();
};
conn.on('open', function () {
renderSyncPanel();
try { conn.send(buildSyncState()); } catch (_) {}
});
conn.on('data', function (data) {
if (data && data.t === 'hello') {
try { conn.send(buildSyncState()); } catch (_) {}
}
});
conn.on('close', drop);
conn.on('error', drop);
}
function createSyncSession() {
if (syncState.role === 'host' || syncState.role === 'joining') return;
if (syncState.role === 'follower') leaveSyncSession(true);
setSyncStatus('Creando c\u00f3digo\u2026', '');
renderSyncPanel();
var code = generateSyncCode();
connectMqttClient(function (client) {
if (syncState.role === 'host' || syncState.role === 'joining') {
try { client.disconnect(); } catch (_) {}
return;
}
syncState.role = 'host';
syncState.code = code;
syncState.transport = 'mqtt';
syncState.mqttClient = client;
syncState.mqttTopic = mqttTopicForCode(code);
syncState.mqttFollowers = [];
try { client.subscribe(syncState.mqttTopic, { qos: 0 }); } catch (_) {}
updateSyncUrlParam(code);
startSyncHeartbeat();
renderSyncPanel();
setSyncStatus('C\u00f3digo listo. Comparte el QR o el c\u00f3digo con quienes est\u00e9n en este evento.', 'ok');
broadcastSync(true);
}, function () {
createSyncSessionPeerJs();
});
}
function createSyncSessionPeerJs() {
if (syncState.role === 'host' || syncState.role === 'joining') return;
setSyncStatus('Creando c\u00f3digo\u2026', '');
renderSyncPanel();
ensurePeerJsLoaded().then(function (PeerCtor) {
if (!PeerCtor) throw new Error('PeerJS no disponible');
return new Promise(function (resolve, reject) {
var attempts = 0;
var settled = false;
function tryCreate() {
var code = generateSyncCode();
var peer = null;
try {
peer = new PeerCtor(syncPeerId(code), { debug: 0 });
} catch (err) {
reject(err);
return;
}
peer.on('open', function () {
if (settled) return;
settled = true;
syncState.role = 'host';
syncState.code = code;
syncState.transport = 'peerjs';
syncState.peer = peer;
if (!syncState.conns) syncState.conns = [];
updateSyncUrlParam(code);
startSyncHeartbeat();
renderSyncPanel();
setSyncStatus('C\u00f3digo listo. Comp\u00e1rtelo con quienes est\u00e9n en este evento.', 'ok');
broadcastSync(true);
resolve(code);
});
peer.on('connection', function (conn) { handleHostConnection(conn); });
peer.on('disconnected', function () {
try { peer.reconnect(); } catch (_) {}
});
peer.on('error', function (err) {
if (!settled && err && err.type === 'unavailable-id') {
try { peer.destroy(); } catch (_) {}
if (++attempts <= 3) tryCreate();
else reject(new Error('No se pudo reservar un c\u00f3digo'));
} else if (!settled) {
settled = true;
reject(err || new Error('Error de conexi\u00f3n'));
}
});
}
tryCreate();
});
}).catch(function () {
syncState.role = null;
syncState.code = '';
setSyncStatus('No se pudo crear la sesi\u00f3n. Revisa tu conexi\u00f3n a internet e int\u00e9ntalo de nuevo.', 'err');
renderSyncPanel();
});
}
function failJoinSync(msg) {
var codeKept = syncState.code;
leaveSyncSession(true);
syncState.code = codeKept;
syncState.reconnects = 0;
setSyncStatus(msg, 'err');
renderSyncPanel();
}
function scheduleFollowerReconnect() {
if (syncState.role !== 'follower' && syncState.role !== 'joining') return;
if (syncState.hostEnded || syncState.reconnects >= 3) {
failJoinSync('Se perdi\u00f3 la conexi\u00f3n con el anfitri\u00f3n. Tu lista qued\u00f3 guardada en este tel\u00e9fono; pulsa Unirme para volver a intentarlo.');
return;
}
syncState.reconnects++;
var code = syncState.code;
leaveSyncSession(true);
syncState.code = code;
setSyncStatus('Conexi\u00f3n perdida. Reconectando (' + syncState.reconnects + '/3)\u2026', 'err');
renderSyncPanel();
setTimeout(function () {
if (syncState.role === null && !syncState.hostEnded) joinSyncSession(code, true);
}, 1800);
}
function joinSyncSession(rawCode, isReconnect) {
if (!isReconnect) {
syncState.reconnects = 0;
syncState.hostEnded = false;
}
var code = normalizeSyncCode(rawCode);
if (code.length !== 6) {
setSyncStatus('Escribe el c\u00f3digo de 6 caracteres que te compartieron.', 'err');
renderSyncPanel();
return;
}
if (syncState.role === 'host' || syncState.role === 'follower' || syncState.role === 'joining') leaveSyncSession(true);
if (audio && typeof audio.unlockAudio === 'function') {
try { audio.unlockAudio(); } catch (_) {}
}
appState.followMuted = true;
syncEngineAudioSettings();
syncState.role = 'joining';
syncState.code = code;
syncState.joinStartedAt = Date.now();
syncState.lastSyncMsgAt = 0;
startSyncHeartbeat();
setSyncStatus('Conectando con el anfitri\u00f3n\u2026', '');
renderSyncPanel();
connectMqttClient(function (client, cid) {
if (syncState.role !== 'joining' && syncState.role !== 'follower') {
try { client.disconnect(); } catch (_) {}
return;
}
syncState.transport = 'mqtt';
syncState.mqttClient = client;
syncState.mqttTopic = mqttTopicForCode(code);
try { client.subscribe(syncState.mqttTopic, { qos: 0 }); } catch (_) {}
publishMqtt({ t: 'hello', from: cid }, false);
}, function () {
joinSyncSessionPeerJs(code);
});
}
function joinSyncSessionPeerJs(code) {
ensurePeerJsLoaded().then(function (PeerCtor) {
if (!PeerCtor) throw new Error('PeerJS no disponible');
var peer = new PeerCtor({ debug: 0 });
syncState.peer = peer;
peer.on('open', function () {
var conn = peer.connect(syncPeerId(code), { reliable: true });
syncState.conn = conn;
var done = false;
conn.on('open', function () {
if (done) return;
done = true;
if (syncState.role !== 'joining') return;
syncState.role = 'follower';
syncState.transport = 'peerjs';
updateSyncUrlParam(code);
renderSyncPanel();
setSyncStatus('Conectado. Siguiendo al anfitri\u00f3n en silencio.', 'ok');
try { conn.send({ t: 'hello' }); } catch (_) {}
});
conn.on('data', function (data) { applySyncState(data); });
conn.on('close', function () {
if (syncState.role === 'follower') {
scheduleFollowerReconnect();
}
});
conn.on('error', function () {
if (!done && syncState.role === 'joining') {
done = true;
scheduleFollowerReconnect();
}
});
setTimeout(function () {
if (!done && syncState.role === 'joining') {
done = true;
scheduleFollowerReconnect();
}
}, 15000);
});
peer.on('disconnected', function () {
try { peer.reconnect(); } catch (_) {}
});
peer.on('error', function (err) {
if (syncState.role === 'joining') {
if (err && err.type === 'browser-incompatible') {
failJoinSync('Este navegador no soporta la sincronizaci\u00f3n en tiempo real. Prueba con Chrome o Safari actualizados.');
} else {
scheduleFollowerReconnect();
}
} else if (syncState.role === 'follower' && err && err.type === 'network') {
setSyncStatus('Sin conexi\u00f3n con el anfitri\u00f3n. Reconectando\u2026', 'err');
}
});
}).catch(function () {
appState.followMuted = false;
syncEngineAudioSettings();
syncState.role = null;
syncState.code = '';
setSyncStatus('No se pudo conectar. Revisa tu conexi\u00f3n a internet e int\u00e9ntalo de nuevo.', 'err');
renderSyncPanel();
});
}
function leaveSyncSession(silent) {
var wasFollower = syncState.role === 'follower' || syncState.role === 'joining';
var mqttClientToClose = syncState.mqttClient;
var mqttByeSent = false;
if (syncState.role === 'host' && syncState.transport === 'mqtt' && mqttClientToClose) {
if (publishMqtt({ t: 'bye' }, false)) mqttByeSent = true;
/* Clear the retained snapshot so late joiners don't see a stale session */
try { mqttClientToClose.send(syncState.mqttTopic, '', 0, true); } catch (_) {}
}
if (syncState.role === 'host') {
syncState.conns.forEach(function (c) {
try { if (c && c.open) c.send({ t: 'bye' }); } catch (_) {}
});
}
try {
syncState.conns.forEach(function (c) {
try { if (c) c.close(); } catch (_) {}
});
} catch (_) {}
syncState.conns = [];
if (syncState.conn) {
try { syncState.conn.close(); } catch (_) {}
}
if (syncState.peer) {
try { syncState.peer.destroy(); } catch (_) {}
}
syncState.peer = null;
syncState.conn = null;
syncState.role = null;
syncState.code = '';
syncState.transport = null;
syncState.mqttClient = null;
syncState.mqttTopic = '';
syncState.mqttFollowers = [];
syncState.lastSyncMsgAt = 0;
syncState.joinStartedAt = 0;
if (mqttClientToClose) {
setTimeout(function () {
try { mqttClientToClose.disconnect(); } catch (_) {}
}, mqttByeSent ? 350 : 0);
}
appState.followMuted = false;
syncEngineAudioSettings();
updateSyncUrlParam('');
if (wasFollower && (isPlaying() || appState.isCountingIn)) stopPlayback(true);
syncState.status = silent ? '' : 'Sesi\u00f3n cerrada.';
syncState.statusType = '';
renderSyncPanel();
syncPlaylistPlayerUi();
}
function copySyncLink() {
var link = getSyncJoinUrl();
var doneMsg = 'Enlace de invitaci\u00f3n copiado.';
if (navigator.clipboard && navigator.clipboard.writeText) {
navigator.clipboard.writeText(link).then(function () {
setSyncStatus(doneMsg, 'ok');
}).catch(function () {
setSyncStatus('Copia este enlace: ' + link, '');
});
} else {
setSyncStatus('Copia este enlace: ' + link, '');
}
}
function followSeekToPulse(pulse) {
if (!appState.compiled) return;
var total = appState.compiled.totalPulses || 0;
var p = Math.max(0, Math.min(total, Number(pulse) || 0));
appState.cursorPulse = p;
var notes = appState.compiled.notes || [];
var rn = 0;
while (rn < notes.length && notes[rn].seqPulse <= p + 0.01) rn++;
appState.nextNotePtr = rn;
var ac = appState.compiled.accompEvents || [];
var ra = 0;
while (ra < ac.length && ac[ra].seqPulse <= p + 0.01) ra++;
appState.nextAccompPtr = ra;
var hmList = appState.compiled.harmonies || [];
var rh = 0;
while (rh < hmList.length && hmList[rh].seqPulse <= p + 0.01) rh++;
appState.nextHarmPtr = rh;
appState.activeNoteIdx = -1;
appState.activeHarmIdx = -1;
appState.activeSylIdx = -1;
syncAllUi();
try { positionBouncingBall(p, rn, false); } catch (_) {}
}
function applySyncState(msg) {
if (!msg) return;
if (syncState.role !== 'follower' && syncState.role !== 'joining') return;
if (msg.t === 'bye') {
syncState.hostEnded = true;
failJoinSync('El anfitri\u00f3n termin\u00f3 la sesi\u00f3n. Tu lista qued\u00f3 guardada en este tel\u00e9fono.');
return;
}
if (msg.t !== 'state') return;
if (msg.code && normalizeSyncCode(msg.code) !== normalizeSyncCode(syncState.code)) return;
if (syncState.role === 'joining' && msg.sentAt && Date.now() - msg.sentAt > 45000) {
/* Stale retained snapshot from a long-dead session: no live host */
scheduleFollowerReconnect();
return;
}
syncState.reconnects = 0;
syncState.lastSyncMsgAt = Date.now();
msg.receivedAt = Date.now();
if (syncState.role === 'joining') {
syncState.role = 'follower';
updateSyncUrlParam(syncState.code);
renderSyncPanel();
setSyncStatus('Conectado. Siguiendo al anfitri\u00f3n en silencio.', 'ok');
}
appState.followMuted = true;
syncEngineAudioSettings();
var changedPl = false;
if (Array.isArray(msg.playlist)) {
var np = msg.playlist.map(String);
if (np.join(',') !== appState.playlist.join(',')) {
appState.playlist = np;
changedPl = true;
}
}
if (msg.playlistMode === 'step' || msg.playlistMode === 'continuous') appState.playlistMode = msg.playlistMode;
appState.plActive = !!msg.plActive;
appState.plIdx = typeof msg.plIdx === 'number' ? msg.plIdx : -1;
appState.plAwaitNext = !!msg.plAwaitNext;
var targetHymn = String(msg.hymnKey || appState.hymnKey);
if (msg.bpm) appState.bpmByHymn[targetHymn] = msg.bpm;
if (msg.transpose != null) appState.transposeByHymn[targetHymn] = msg.transpose || 0;
var needHymn = targetHymn && targetHymn !== String(appState.hymnKey);
var needPhrasePos = !needHymn && appState.activeHymnDef && (Number(msg.stanzaIdx) !== appState.stanzaIdx || Number(msg.phraseIdx) !== appState.phraseIdx);
if (needHymn) {
openHymn(targetHymn, false, { keepQueue: true }).then(function () {
if (syncState.role !== 'follower' && syncState.role !== 'joining') return;
if (!appState.activeHymnDef || !appState.compiled) return;
loadPhrase(targetHymn, Number(msg.stanzaIdx) || 0, Number(msg.phraseIdx) || 0, false);
followSeekToPulse(msg.pulse);
if (msg.playing) {
startPlayback('auto');
els.orbCaption.textContent = 'Siguiendo al anfitri\u00f3n \u00b7 Piano silenciado';
} else {
syncAllUi();
}
syncPlaylistPlayerUi();
}).catch(function () {});
} else if (needPhrasePos) {
if (isPlaying() || appState.isCountingIn || appState.isLoadingSamples) stopPlayback(true);
loadPhrase(appState.hymnKey, Number(msg.stanzaIdx) || 0, Number(msg.phraseIdx) || 0, false);
followSeekToPulse(msg.pulse);
if (msg.playing) {
startPlayback('auto');
els.orbCaption.textContent = 'Siguiendo al anfitri\u00f3n \u00b7 Piano silenciado';
} else {
syncAllUi();
}
} else if (msg.playing) {
if (!isPlaying() && !appState.isCountingIn && !appState.isLoadingSamples) {
followSeekToPulse(msg.pulse);
startPlayback('auto');
els.orbCaption.textContent = 'Siguiendo al anfitri\u00f3n \u00b7 Piano silenciado';
} else if (appState.compiled) {
var expected = (Number(msg.pulse) || 0) + ((Date.now() - msg.receivedAt) / 1000) * (getCurrentBpm() / 60);
var localPulse = appState.cursorPulse || 0;
try {
var fctx = audio && audio.getAudioContext ? audio.getAudioContext() : null;
if (fctx) localPulse = Math.max(0, audioTimeToPulse(audio.getVisualAudioTime(fctx), getCurrentBpm()));
} catch (_) {}
if (Math.abs(localPulse - expected) > 1.25) followSeekToPulse(expected);
}
} else {
if (!appState.plTimer) {
if (isPlaying() || appState.isCountingIn || appState.isLoadingSamples) stopPlayback(true);
if (appState.compiled) followSeekToPulse(msg.pulse);
}
}
if (changedPl) {
persist();
els.plBadge.textContent = String(appState.playlist.length);
updateUrlDeepLink();
if (appState.view === 'playlist') renderPlaylistView();
}
syncPlaylistPlayerUi();
}
var _playlistDelegated = false;
function renderPlaylistView() {
els.plBadge.textContent = String(appState.playlist.length);
var rows = appState.playlist.map(function (k, idx) {
var m = appState.indexMap ? appState.indexMap[k] : null;
var title = m ? m.t : ('Himno ' + k);
return '<div class="hm-pl-row" data-pl-row="' + idx + '">' +
'<button type="button" class="hm-mini-btn" data-pl-play="' + idx + '" title="Reproducir desde este himno">\u25b6</button>' +
'<button type="button" class="hm-pl-item-btn" data-open-hymn="' + k + '"><span style="color:var(--hm-rubric);font-weight:700;">' + k + '</span> \u00b7 ' + escHtml(title) + '</button>' +
'<div class="hm-hc-actions">' +
'<button type="button" class="hm-mini-btn" data-move="' + idx + ':-1" title="Subir">\u2191</button>' +
'<button type="button" class="hm-mini-btn" data-move="' + idx + ':1" title="Bajar">\u2193</button>' +
'<button type="button" class="hm-mini-btn" data-rm="' + idx + '" title="Quitar">\u2715</button>' +
'</div>' +
'</div>';
}).join('');
els.viewPlaylist.innerHTML =
'<div class="hm-playlist-panel">' +
'<div class="hm-pl-head">' +
'<div><h2 style="font-family:var(--hm-font-book);margin:0;">Mi Lista</h2><span style="font-size:12px;color:var(--hm-muted);">Agrega himnos desde el cat\u00e1logo y comp\u00e1rtelos con un solo enlace.</span></div>' +
'<div style="display:flex;gap:6px;flex-wrap:wrap;">' +
(appState.playlist.length ? '<button type="button" class="hm-tab-btn is-active" id="hmPlStart">Cantar Lista</button>' : '') +
(appState.playlist.length ? '<button type="button" class="hm-chip" id="hmPlCopy">Copiar enlace</button>' : '') +
(appState.playlist.length ? '<button type="button" class="hm-chip" id="hmPlClear">Vaciar</button>' : '') +
'</div>' +
'</div>' +
'<div id="hmPlCopyNote" style="font-size:12px;color:#15803d;margin-bottom:6px;" hidden>Enlace copiado al portapapeles.</div>' +
playlistPlayerHtml() +
'<div class="hm-pl-items">' + (rows || '<p style="color:var(--hm-muted);font-style:italic;">Tu lista est\u00e1 vac\u00eda. Toca \u201c+ Lista\u201d en cualquier himno del cat\u00e1logo o carga el Domingo de Hoy.</p>') + '</div>' +
'<div class="hm-sync-panel" id="hmSyncPanel">' + syncPanelHtml() + '</div>' +
'</div>';
syncPlaylistPlayerUi();
renderSyncQr();
if (!_playlistDelegated) {
_playlistDelegated = true;
els.viewPlaylist.addEventListener('click', function (ev) {
var target = ev.target;
if (target.closest('#hmPlStart')) {
if (appState.playlist.length) startPlaylistPlayback(0);
return;
}
if (target.closest('#hmPlPlayPause')) { togglePlaylistPlayback(); return; }
if (target.closest('#hmPlPrev')) { playlistStepHymn(-1); return; }
if (target.closest('#hmPlNext')) { playlistStepHymn(1); return; }
if (target.closest('#hmPlStop')) { stopPlaylistPlayback(); return; }
var modeBtn = target.closest('[data-pl-mode]');
if (modeBtn) { setPlaylistMode(modeBtn.getAttribute('data-pl-mode')); return; }
var rowPlay = target.closest('[data-pl-play]');
if (rowPlay) { startPlaylistPlayback(Number(rowPlay.getAttribute('data-pl-play'))); return; }
if (target.closest('#hmSyncCreate')) { createSyncSession(); return; }
if (target.closest('#hmSyncJoin')) {
var codeInp = document.getElementById('hmSyncCodeInput');
joinSyncSession(codeInp ? codeInp.value : '');
return;
}
if (target.closest('#hmSyncLeave')) { leaveSyncSession(false); return; }
if (target.closest('#hmSyncCopyLink')) { copySyncLink(); return; }
if (target.closest('#hmPlCopy')) {
var link = getSharePlaylistUrl();
if (navigator.clipboard && navigator.clipboard.writeText) {
navigator.clipboard.writeText(link).catch(function () {});
}
var note = document.getElementById('hmPlCopyNote');
if (note) { note.hidden = false; note.textContent = 'Enlace listo: ' + link; }
return;
}
if (target.closest('#hmPlClear')) {
stopPlaylistPlayback();
appState.playlist = [];
persist();
updateUrlDeepLink();
renderPlaylistView();
return;
}
var mv = target.closest('[data-move]');
if (mv) {
var parts = mv.getAttribute('data-move').split(':');
var idx = Number(parts[0]), dir = Number(parts[1]);
var to = idx + dir;
if (to < 0 || to >= appState.playlist.length) return;
var tmp = appState.playlist[idx];
appState.playlist[idx] = appState.playlist[to];
appState.playlist[to] = tmp;
appState.plIdx = appState.playlist.indexOf(String(appState.hymnKey));
persist();
updateUrlDeepLink();
renderPlaylistView();
return;
}
var rm = target.closest('[data-rm]');
if (rm) {
appState.playlist.splice(Number(rm.getAttribute('data-rm')), 1);
appState.plIdx = appState.playlist.indexOf(String(appState.hymnKey));
broadcastSync(true);
persist();
updateUrlDeepLink();
renderPlaylistView();
return;
}
var openB = target.closest('[data-open-hymn]');
if (openB) {
if (syncState.role === 'follower' || syncState.role === 'joining') {
setSyncStatus('Est\u00e1s siguiendo al anfitri\u00f3n: tu pantalla sigue la m\u00fasica autom\u00e1ticamente.', 'err');
renderSyncPanel();
} else {
openHymn(openB.getAttribute('data-open-hymn'));
}
}
});
}
}
var _singDelegated = false;
function ensureSingDelegation() {
if (_singDelegated) return;
_singDelegated = true;
els.viewSing.addEventListener('change', function (ev) {
var sel = ev.target && ev.target.closest && ev.target.closest('[data-bible-ver]');
if (sel && HM_BIBLE_VERSIONS[sel.value]) {
appState.bibleVersion = sel.value;
persist();
renderSingBibleInline();
}
});
els.viewSing.addEventListener('click', function (ev) {
var target = ev.target;
var scBtn = target.closest('[data-sc-hymn]');
if (scBtn) {
ev.stopPropagation();
var hk = scBtn.getAttribute('data-sc-hymn');
var rIdx = Number(scBtn.getAttribute('data-sc-idx'));
if (appState.openSingBible && appState.openSingBible.hymnKey === hk && appState.openSingBible.refIdx === rIdx) {
appState.openSingBible = null;
var footSc = els.viewSing.querySelector('#hmSingScripture');
if (footSc) footSc.innerHTML = renderClickableScriptureHtml(hk, -1, null);
var host = document.getElementById('hmSingBibleSlot');
if (host) host.innerHTML = '';
} else {
appState.openSingBible = { hymnKey: hk, refIdx: rIdx };
renderSingBibleInline();
}
return;
}
if (target.closest('[data-bible-close]')) {
ev.stopPropagation();
var prevHk = appState.openSingBible ? appState.openSingBible.hymnKey : String((appState.activeHymnDef && appState.activeHymnDef.number) || appState.hymnKey);
appState.openSingBible = null;
var footSc2 = els.viewSing.querySelector('#hmSingScripture');
if (footSc2) footSc2.innerHTML = renderClickableScriptureHtml(prevHk, -1, null);
var host2 = document.getElementById('hmSingBibleSlot');
if (host2) host2.innerHTML = '';
return;
}
var jmp = target.closest('[data-jump-hymn]');
if (jmp) { openHymn(jmp.getAttribute('data-jump-hymn')); return; }
var catEl = target.closest('[data-cat-type]');
if (catEl) {
openCategory(catEl.getAttribute('data-cat-type'), catEl.getAttribute('data-cat-key'), catEl.getAttribute('data-cat-label'));
return;
}
if (target.closest('#hmSingFav')) {
toggleFavorite(String((appState.activeHymnDef && appState.activeHymnDef.number) || appState.hymnKey));
renderSingReader();
return;
}
if (target.closest('#hmSingPl')) {
toggleInPlaylist(String((appState.activeHymnDef && appState.activeHymnDef.number) || appState.hymnKey));
renderSingReader();
return;
}
if (target.closest('#hmApplySugTrans')) {
var kCur = String((appState.activeHymnDef && appState.activeHymnDef.number) || appState.hymnKey);
var metaCur = appState.indexMap ? appState.indexMap[kCur] : null;
if (metaCur && appState.vocalRange && coach) {
var s = coach.suggestTransposition(metaCur.lo, metaCur.hi, appState.vocalRange);
if (s && s.status === 'shift') setTranspose(s.semitones);
}
return;
}
var lineEl = target.closest('[data-sr-from]');
if (lineEl) {
if (appState.dockMinimized) { appState.dockMinimized = false; syncDockVisibility(); }
loadPhrase(appState.hymnKey, Number(lineEl.getAttribute('data-sr-stanza')), Number(lineEl.getAttribute('data-sr-from')), true);
setTimeout(function () { scrollHymnLineAboveDock(lineEl, false); }, 50);
}
});
}
var HL_COLOPHON_HTML = '<div class="hl-colophon-cross"><svg width="26" height="26" viewBox="0 0 36 36" aria-hidden="true"><path d="M14 3 H22 V14 H33 V22 H22 V33 H14 V22 H3 V14 H14 Z" fill="none" stroke="#b31038" stroke-width="1.6"/></svg></div>';
function renderSingReader() {
ensureSingDelegation();
var h = appState.activeHymnDef;
if (!h) {
els.viewSing.innerHTML = '<div class="hm-reader-card"><p>Cargando himno\u2026</p></div>';
return;
}
var k = String(h.number || appState.hymnKey);
var meta = appState.indexMap ? appState.indexMap[k] : null;
var isFav = appState.favorites.indexOf(k) !== -1;
var inPl = appState.playlist.indexOf(k) !== -1;
var plBanner = '';
var plPos = appState.playlist.indexOf(k);
if (plPos !== -1 && appState.playlist.length > 0) {
var prevPl = plPos > 0 ? appState.playlist[plPos - 1] : null;
var nextPl = plPos + 1 < appState.playlist.length ? appState.playlist[plPos + 1] : null;
plBanner =
'<div class="hm-pl-banner">' +
'<span>\ud83d\udccb Lista del Culto \u00b7 Himno ' + (plPos + 1) + ' de ' + appState.playlist.length + '</span>' +
'<div style="display:flex;gap:5px;">' +
(prevPl ? '<button type="button" class="hm-mini-btn" data-jump-hymn="' + prevPl + '">\u2039 Anterior (' + prevPl + ')</button>' : '') +
(nextPl ? '<button type="button" class="hm-mini-btn is-on" data-jump-hymn="' + nextPl + '">Siguiente (' + nextPl + ') \u203a</button>' : '') +
'</div>' +
'</div>';
}
var comfortHtml = '';
if (appState.vocalRange && coach && meta && meta.lo != null && meta.hi != null) {
var sug = coach.suggestTransposition(meta.lo, meta.hi, appState.vocalRange);
if (sug) {
var curT = getCurrentTranspose();
comfortHtml = '<div class="hm-comfort-pill"><span>\ud83c\udfa4 ' + escHtml(sug.label) + '</span>' +
(sug.status === 'shift' && curT !== sug.semitones
? '<button type="button" class="hm-mini-btn is-on" id="hmApplySugTrans">Aplicar ' + (sug.semitones > 0 ? '+' : '') + sug.semitones + ' st</button>'
: '') +
'</div>';
}
}
var stanzasHtml = h.stanzaNums.map(function (sNum, sIdx) {
var act = audio.activeIdxs(h, sIdx);
var linesHtml = '';
var pos = 0;
while (pos < act.length) {
var ph = h.phrases[act[pos]];
if (ph.isRefrain && sIdx > 0) {
var end = pos;
var parts = [];
while (end < act.length && h.phrases[act[end]].isRefrain) {
parts.push(ph.lines ? h.phrases[act[end]].lines[sIdx] : '');
end++;
}
linesHtml += '<div class="hm-line is-refrain-line" data-sr-stanza="' + sIdx + '" data-sr-from="' + pos + '" data-sr-to="' + (end - 1) + '">' + escHtml('Estribillo: ' + parts.join(' ')) + '</div>';
pos = end;
} else {
linesHtml += '<div class="hm-line' + (ph.isRefrain ? ' is-refrain-line' : '') + '" data-sr-stanza="' + sIdx + '" data-sr-from="' + pos + '" data-sr-to="' + pos + '">' + escHtml((ph.lines && ph.lines[sIdx]) || '') + '</div>';
pos++;
}
}
return '<div class="hm-stanza" data-sr-stanza-card="' + sIdx + '"><div class="hm-stanza-num">' + sNum + '</div><div class="hm-stanza-lines">' + linesHtml + '</div></div>';
}).join('');
var oDrawer = k === '371'
? '<details class="hm-o-details"><summary>Las Ant\u00edfonas de la \u201c\u00a1Oh!\u201d (17\u201323 de diciembre)</summary>' +
'<div style="margin-top:8px;font-size:15px;line-height:1.4;display:grid;gap:7px;">' +
'<div><b><i>17 dic:</i></b> \u00a1Oh, Sabidur\u00eda!\u2026 Ven y mu\u00e9stranos el camino de la salvaci\u00f3n.</div>' +
'<div><b><i>18 dic:</i></b> \u00a1Oh, Adonai!, Pastor de la casa de Israel\u2026 Ven a librarnos con el poder de tu brazo.</div>' +
'<div><b><i>19 dic:</i></b> \u00a1Oh, Renuevo del tronco de Jes\u00e9!\u2026 Ven a librarnos, no tardes m\u00e1s.</div>' +
'<div><b><i>20 dic:</i></b> \u00a1Oh, Llave de David!\u2026 Ven y libra a los cautivos que viven en tinieblas.</div>' +
'<div><b><i>21 dic:</i></b> \u00a1Oh, Sol!, que naces de lo alto\u2026 Ven ahora a iluminar a los que viven en tinieblas.</div>' +
'<div><b><i>22 dic:</i></b> \u00a1Oh, Rey de las naciones!\u2026 Ven y salva al hombre que formaste del barro de la tierra.</div>' +
'<div><b><i>23 dic:</i></b> \u00a1Oh, Emanuel!, Rey y Legislador nuestro\u2026 Ven a salvarnos, Se\u00f1or Dios nuestro.</div>' +
'</div></details>'
: '';
var prevNum = Number(k) > 371 ? String(Number(k) - 1) : null;
var nextNum = Number(k) < 1040 ? String(Number(k) + 1) : null;
var topicSeasonHtml = '';
if (h.section) {
var sTopKey = normCatKey(h.section);
var sTopCnt = getCategoryKeys('topic', sTopKey).length;
topicSeasonHtml = '<button type="button" class="hm-meta-link" data-cat-type="topic" data-cat-key="' + escHtml(sTopKey) + '" data-cat-label="' + escHtml(h.section) + '" title="Ver los ' + sTopCnt + ' himnos de ' + escHtml(h.section) + '">' + escHtml(h.section.toUpperCase()) + (sTopCnt > 1 ? ' <span class="hm-link-cnt">(' + sTopCnt + ')</span>' : '') + '</button>';
}
var tuneSeasonHtml = '';
if (h.tune) {
var sTuneKey = normCatKey(h.tune);
var sTuneCnt = getCategoryKeys('tune', sTuneKey).length;
var sTuneTip = sTuneCnt > 1 ? ('Ver los ' + sTuneCnt + ' himnos con la melod\u00eda ' + h.tune) : ('Ver categor\u00eda de la melod\u00eda ' + h.tune);
tuneSeasonHtml = '<button type="button" class="hm-meta-link" data-cat-type="tune" data-cat-key="' + escHtml(sTuneKey) + '" data-cat-label="' + escHtml(h.tune) + '" title="' + escHtml(sTuneTip) + '">' + escHtml(h.tune) + (sTuneCnt > 1 ? ' <span class="hm-link-cnt">(' + sTuneCnt + ')</span>' : '') + '</button>';
}
var meterSeasonHtml = '';
if (h.meter) {
var sMeterKey = normCatKey(h.meter);
var sMeterCnt = getCategoryKeys('meter', sMeterKey).length;
var sMeterTip = sMeterCnt > 1 ? ('Ver los ' + sMeterCnt + ' himnos con m\u00e9trica ' + h.meter) : ('Ver categor\u00eda de m\u00e9trica ' + h.meter);
meterSeasonHtml = '<button type="button" class="hm-meta-link" data-cat-type="meter" data-cat-key="' + escHtml(sMeterKey) + '" data-cat-label="' + escHtml(h.meter) + '" title="' + escHtml(sMeterTip) + '">' + escHtml(h.meter) + (sMeterCnt > 1 ? ' <span class="hm-link-cnt">(' + sMeterCnt + ')</span>' : '') + '</button>';
}
var creditsFootHtml = renderClickableCreditsHtml(k, h.credits || '');
var singActiveRefIdx = (appState.openSingBible && String(appState.openSingBible.hymnKey) === k) ? appState.openSingBible.refIdx : -1;
var scriptureFootHtml = renderClickableScriptureHtml(k, singActiveRefIdx, null);
var singCatInfo = appState.catIndex && appState.catIndex.byHymn.get(k);
if (!singCatInfo || (!singCatInfo.authors.length && !singCatInfo.composers.length && h.credits)) {
var fbSpans = parseCreditsSpans(h.credits || '');
var fbAuth = [], fbComp = [], fbSeenA = {}, fbSeenC = {};
fbSpans.forEach(function (sp) {
if (sp.isAuthor && !fbSeenA[sp.key]) { fbSeenA[sp.key] = 1; fbAuth.push({ key: sp.key, label: sp.label, type: sp.type }); }
if (sp.isComposer && !fbSeenC[sp.key]) { fbSeenC[sp.key] = 1; fbComp.push({ key: sp.key, label: sp.label, type: sp.type }); }
});
singCatInfo = {
tuneKey: h.tune ? normCatKey(h.tune) : (singCatInfo ? singCatInfo.tuneKey : ''),
tuneLabel: h.tune || (singCatInfo ? singCatInfo.tuneLabel : ''),
authors: fbAuth,
composers: fbComp
};
}
var aboutHymnsLoaded = Boolean(appState.aboutRepo && appState.aboutRepo.hymns);
var aboutHymnEntry = aboutHymnsLoaded ? getAboutEntry('hymns', k) : null;
var singAboutHtml = '<div id="hmSingAboutSlot">' +
renderAboutSectionHtml({ kind: 'hymn', key: k, entry: aboutHymnEntry, catInfo: singCatInfo, isLoading: !aboutHymnsLoaded }) +
'</div>';
els.viewSing.innerHTML =
'<article class="hm-reader-card">' +
plBanner +
'<div class="hm-reader-season"><span>' + topicSeasonHtml + ' \u00b7 CANTATA</span><span>' + tuneSeasonHtml + (meterSeasonHtml ? (tuneSeasonHtml ? ' \u00b7 ' : '') + meterSeasonHtml : '') + '</span></div>' +
'<div class="hm-reader-title-row">' +
'<div class="hm-reader-title-left"><span class="hm-reader-num">' + h.number + '</span><h1 class="hm-reader-title">' + escHtml(h.title) + '</h1></div>' +
'<div class="hm-reader-tools">' +
(prevNum ? '<button type="button" class="hm-mini-btn" data-jump-hymn="' + prevNum + '" title="Himno anterior">\u2039 ' + prevNum + '</button>' : '') +
(nextNum ? '<button type="button" class="hm-mini-btn" data-jump-hymn="' + nextNum + '" title="Himno siguiente">' + nextNum + ' \u203a</button>' : '') +
'<button type="button" class="hm-mini-btn hm-fav-btn' + (isFav ? ' is-on' : '') + '" id="hmSingFav" aria-pressed="' + (isFav ? 'true' : 'false') + '" title="' + (isFav ? 'Quitar de favoritos' : 'Marcar como favorito') + '">' + heartSvg(isFav) + ' <span>Favorito</span></button>' +
'<button type="button" class="hm-mini-btn' + (inPl ? ' is-on' : '') + '" id="hmSingPl">' + (inPl ? 'En Lista' : '+ Lista') + '</button>' +
'</div>' +
'</div>' +
comfortHtml +
'<p class="hm-reader-hint">Toca cualquier verso para cargarlo en el reproductor; mant\u00e9n la esfera o pulsa \u25b6 para cantar frase por frase.</p>' +
'<div class="hm-stanzas-list">' + stanzasHtml + '</div>' +
oDrawer +
HL_COLOPHON_HTML +
'<div class="hm-meta-foot"><span>' + creditsFootHtml + '</span><i id="hmSingScripture">' + scriptureFootHtml + '</i></div>' +
'<div id="hmSingBibleSlot"></div>' +
singAboutHtml +
'</article>';
if (!aboutHymnsLoaded) {
(function (reqKey, reqCatInfo) {
ensureAboutLoaded('hymns').then(function () {
if (String(appState.hymnKey) !== String(reqKey)) return;
var slot = document.getElementById('hmSingAboutSlot');
if (!slot) return;
slot.innerHTML = renderAboutSectionHtml({
kind: 'hymn',
key: reqKey,
entry: getAboutEntry('hymns', reqKey),
catInfo: reqCatInfo,
isLoading: false
});
});
})(k, singCatInfo);
}
if (singActiveRefIdx >= 0) renderSingBibleInline();
syncReaderHighlights();
}
function scrollHymnLineAboveDock(el, forceScroll) {
if (!el || typeof el.getBoundingClientRect !== 'function' || typeof window === 'undefined') return;
var rect = el.getBoundingClientRect();
if (rect.width === 0 && rect.height === 0) return;
var vh = window.innerHeight || 800;
var isMob = (window.innerWidth || 1024) <= 680;
var dockVis = Boolean(els.dock && els.dock.classList.contains('is-visible'));
var dockH = dockVis ? (appState.dockMinimized ? Math.max(44, els.dock.offsetHeight || 48) : Math.max(isMob ? 170 : 190, els.dock.offsetHeight || (isMob ? 230 : 250))) : 0;
var topSafe = isMob ? 64 : 84;
var bottomSafe = Math.max(topSafe + 72, vh - dockH - 14);
var visibleBand = Math.max(72, bottomSafe - topSafe);
var anchorY = topSafe + Math.min(isMob ? 34 : 76, Math.round(visibleBand * 0.22));
if (forceScroll || rect.top < topSafe + 4 || rect.bottom > bottomSafe) {
var curY = window.scrollY != null ? window.scrollY : (window.pageYOffset || 0);
var targetY = Math.max(0, Math.round(curY + rect.top - anchorY));
if (Math.abs(targetY - curY) >= 12) {
try { window.scrollTo({ top: targetY, behavior: 'smooth' }); } catch (_) { window.scrollTo(0, targetY); }
}
}
}
function syncReaderHighlights(forceScroll) {
var cards = els.viewSing.querySelectorAll('[data-sr-stanza-card]');
cards.forEach(function (c) {
c.classList.toggle('is-active-stanza', Number(c.getAttribute('data-sr-stanza-card')) === appState.stanzaIdx);
});
var lines = els.viewSing.querySelectorAll('[data-sr-from]');
var activeLineEl = null;
var activeSinglePhrase = false;
lines.forEach(function (l) {
if (l._hmRawText == null) l._hmRawText = l.textContent;
var sIdx = Number(l.getAttribute('data-sr-stanza'));
var from = Number(l.getAttribute('data-sr-from'));
var to = Number(l.getAttribute('data-sr-to'));
var match = (sIdx === appState.stanzaIdx) && appState.phraseIdx >= from && appState.phraseIdx <= to;
l.classList.toggle('is-active-line', match);
if (match) {
activeLineEl = l;
activeSinglePhrase = (from === to);
} else if (l._hmHasSyls) {
l.textContent = l._hmRawText;
l._hmHasSyls = false;
l._hmRenderedKey = null;
}
});
if (activeLineEl && activeSinglePhrase && appState.compiled && appState.compiled.sylTokens && appState.compiled.sylTokens.length) {
var cKey = appState.compiled.cacheKey || (appState.hymnKey + '|' + appState.stanzaIdx + '|' + appState.phraseIdx);
if (activeLineEl._hmRenderedKey !== cKey || !activeLineEl._hmHasSyls) {
var tokens = appState.compiled.sylTokens;
activeLineEl.innerHTML = tokens.map(function (tok, idx) {
var prefix = (idx > 0 && !tok.joinPrev) ? ' ' : '';
var cls = 'hm-syl';
if (appState.activeSylIdx >= 0) {
if (idx < appState.activeSylIdx) cls += ' is-sung';
else if (idx === appState.activeSylIdx) cls += ' is-current';
}
return prefix + '<span class="' + cls + '">' + escHtml(tok.text) + '</span>';
}).join('');
activeLineEl._hmHasSyls = true;
activeLineEl._hmRenderedKey = cKey;
}
activePhraseDom.sylEls = Array.prototype.slice.call(activeLineEl.querySelectorAll('.hm-syl'));
for (var si = 0; si < activePhraseDom.sylEls.length; si++) {
activePhraseDom.sylEls[si].classList.toggle('is-sung', appState.activeSylIdx >= 0 && si < appState.activeSylIdx);
activePhraseDom.sylEls[si].classList.toggle('is-current', appState.activeSylIdx >= 0 && si === appState.activeSylIdx);
}
} else {
activePhraseDom.sylEls = [];
}
if (activeLineEl && appState.view === 'sing' && (forceScroll || isPlaying())) {
scrollHymnLineAboveDock(activeLineEl, Boolean(forceScroll));
}
}
function formatSvgUndertiesAndChords(svgEl) {
if (!svgEl) return;
svgEl.querySelectorAll('g.mNum').forEach(function (el) { el.remove(); });
svgEl.querySelectorAll('g.harm tspan, g.harm text').forEach(function (t) {
if (t.childNodes.length === 1 && t.childNodes[0].nodeType === 3) {
t.textContent = t.textContent.replace(/\/([A-G])/, function (m, c) { return '/' + c.toLowerCase(); });
}
});
var leafTspans = Array.from(svgEl.querySelectorAll('g.syl tspan')).filter(function (el) {
return el.children.length === 0 && el.textContent.indexOf('\u203f') !== -1;
});
leafTspans.forEach(function (leaf) {
var rawTxt = leaf.textContent;
var parentFs = parseFloat(leaf.getAttribute('font-size') || (leaf.parentElement && leaf.parentElement.getAttribute('font-size')) || '380') || 380;
var tieFs = Math.round(parentFs * 0.78) + 'px';
var parts = rawTxt.split('\u203f');
leaf.textContent = '';
parts.forEach(function (part, idx) {
if (part) leaf.appendChild(document.createTextNode(part));
if (idx < parts.length - 1) {
var ts = document.createElementNS(SVG_NS, 'tspan');
ts.setAttribute('font-family', "'Segoe UI Symbol', 'Cambria Math', 'Apple Symbols', sans-serif");
ts.setAttribute('font-size', tieFs);
ts.textContent = '\u203f';
leaf.appendChild(ts);
}
});
});
}
function normalizeHarmAlterGlyphs(svgStr) {
return svgStr
.replace(/[\uEA66\u266F]/g, '<tspan style="font-size:42%">#</tspan>')
.replace(/[\uEA64\u266D]/g, '<tspan style="font-size:44%">b</tspan>')
.replace(/\uEA65/g, '');
}
function renderSinglePhraseSvgString(tk, compiled) {
if (phraseSvgCache.has(compiled.cacheKey)) return phraseSvgCache.get(compiled.cacheKey);
var knownOpts = (typeof tk.getOptions === 'function') ? tk.getOptions() : {};
var vOpts = {
pageWidth: 1240, pageHeight: 2400, scale: 46,
pageMarginLeft: 10, pageMarginRight: 10, pageMarginTop: 18, pageMarginBottom: 8,
adjustPageHeight: true, breaks: 'none', header: 'none', footer: 'none',
spacingLinear: 0.44, spacingNonLinear: 0.65,
lyricSize: 3.9, lyricTopMinMargin: 1.9, topMarginHarm: 1.8, bottomMarginHarm: 1.4
};
if ('minLastJustification' in knownOpts) vOpts.minLastJustification = 0;
if ('mNumInterval' in knownOpts) vOpts.mNumInterval = 0;
if ('lyricWordSpace' in knownOpts) vOpts.lyricWordSpace = 1.6;
tk.setOptions(vOpts);
tk.loadData(compiled.xml);
var svgStr = tk.renderToSVG(1);
svgStr = normalizeHarmAlterGlyphs(svgStr
.replace(/\b(fill|stroke|color)=(["'])(?:#000000|#000|black)\2/gi, '$1="currentColor"')
.replace(/\b(fill|stroke|color)\s*:\s*(?:#000000|#000|black)/gi, '$1:currentColor'));
if (phraseSvgCache.size >= 160) {
phraseSvgCache.delete(phraseSvgCache.keys().next().value);
}
phraseSvgCache.set(compiled.cacheKey, svgStr);
return svgStr;
}
function prewarmStanzaPhrases(hymnDef, hymnKey, stanzaIdx, transposeSemis) {
if (!verovioTk || !hymnDef) return;
var sKey = hymnKey + '|' + stanzaIdx + '|t' + transposeSemis;
if (prewarmedStanzas.has(sKey)) return;
prewarmedStanzas.add(sKey);
var idxs = audio.activeIdxs(hymnDef, stanzaIdx).slice();
var pos = 0;
var sched = window.requestIdleCallback || function (cb) { setTimeout(cb, 18); };
function step() {
if (pos >= idxs.length || !verovioTk) return;
var p = idxs[pos++];
var comp = audio.compilePhraseData(hymnDef, hymnKey, p, stanzaIdx, null, transposeSemis);
if (!phraseSvgCache.has(comp.cacheKey)) {
renderSinglePhraseSvgString(verovioTk, comp);
}
if (pos < idxs.length) sched(step, { timeout: 250 });
}
sched(step, { timeout: 120 });
}
function buildMedievalNeumePath(cx, cy, hw, hh) {
var tilt = hh * 0.18, bow = hh * 0.28;
var xL = (cx - hw).toFixed(1), xR = (cx + hw).toFixed(1);
var yTL = (cy - hh + tilt).toFixed(1), yTR = (cy - hh - tilt).toFixed(1);
var yBR = (cy + hh - tilt).toFixed(1), yBL = (cy + hh + tilt).toFixed(1);
var yTC = (cy - hh + bow).toFixed(1), yBC = (cy + hh - bow).toFixed(1);
var xC = cx.toFixed(1);
return 'M ' + xL + ' ' + yTL + ' Q ' + xC + ' ' + yTC + ', ' + xR + ' ' + yTR + ' L ' + xR + ' ' + yBR + ' Q ' + xC + ' ' + yBC + ', ' + xL + ' ' + yBL + ' Z';
}
function buildInclinatumDiamondPath(cx, cy, r) {
var c = r * 0.46;
return 'M ' + cx.toFixed(1) + ' ' + (cy - r).toFixed(1) + ' Q ' + (cx + c).toFixed(1) + ' ' + (cy - c).toFixed(1) + ', ' + (cx + r).toFixed(1) + ' ' + cy.toFixed(1) +
' Q ' + (cx + c).toFixed(1) + ' ' + (cy + c).toFixed(1) + ', ' + cx.toFixed(1) + ' ' + (cy + r).toFixed(1) +
' Q ' + (cx - c).toFixed(1) + ' ' + (cy + c).toFixed(1) + ', ' + (cx - r).toFixed(1) + ' ' + cy.toFixed(1) +
' Q ' + (cx - c).toFixed(1) + ' ' + (cy - c).toFixed(1) + ', ' + cx.toFixed(1) + ' ' + (cy - r).toFixed(1) + ' Z';
}
var _scoreSlotDelegated = false;
function ensureScoreSlotDelegation() {
if (_scoreSlotDelegated) return;
_scoreSlotDelegated = true;
els.scoreSlot.addEventListener('click', function (ev) {
var target = (ev.target && ev.target.nodeType === 3) ? ev.target.parentElement : ev.target;
if (target && !target.closest && target.correspondingUseElement) target = target.correspondingUseElement;
if (!appState.compiled) return;
var nEl = target && target.closest && target.closest('g.note');
if (nEl) {
ev.stopPropagation();
var idx = activePhraseDom.noteEls.indexOf(nEl);
var rec = idx >= 0 ? appState.compiled.notes[idx] : null;
if (!rec) return;
audio.auditionSingleNote(rec.midi);
nEl.classList.add('is-playing');
pendingNoteTimers.push(setTimeout(function () { nEl.classList.remove('is-playing'); }, 420));
return;
}
var hEl = target.closest && target.closest('g.harm');
if (hEl) {
ev.stopPropagation();
var hIdx = activePhraseDom.harmEls.indexOf(hEl);
var hRec = hIdx >= 0 ? (appState.compiled.harmonies.find(function (hm) { return hm.harmIdx === hIdx; }) || appState.compiled.harmonies[hIdx]) : null;
if (!hRec) return;
audio.auditionChord(hRec);
hEl.classList.add('is-playing');
pendingNoteTimers.push(setTimeout(function () { hEl.classList.remove('is-playing'); }, 750));
}
});
}
function mountPhraseScoreIntoDock(compiled) {
if (!verovioTk || !compiled) return;
ensureScoreSlotDelegation();
els.scoreSlot.innerHTML = renderSinglePhraseSvgString(verovioTk, compiled);
var outerSvg = els.scoreSlot.querySelector('svg');
if (!outerSvg) return;
var coordSvg = outerSvg.querySelector('svg.definition-scale') || outerSvg;
formatSvgUndertiesAndChords(outerSvg);
var staffEl = coordSvg.querySelector('g.staff');
var noteEls = Array.from(coordSvg.querySelectorAll('g.note'));
var harmEls = Array.from(coordSvg.querySelectorAll('g.harm'));
/* Pass 1: Pure READ of all bounding boxes (1 single SVG layout pass, zero thrashing) */
var staffTopY = 900;
if (staffEl) try { staffTopY = staffEl.getBBox().y; } catch (_) {}
var measured = noteEls.map(function (nEl, idx) {
var nh = nEl.querySelector('g.notehead') || nEl;
var rec = compiled.notes[idx];
try {
var bb = nh.getBBox();
if (!bb || (bb.width === 0 && bb.height === 0)) return { nh: nh, nEl: nEl, rec: rec, ok: false };
return { nh: nh, nEl: nEl, rec: rec, ok: true, x: bb.x, y: bb.y, w: bb.width, h: bb.height };
} catch (_) {
return { nh: nh, nEl: nEl, rec: rec, ok: false };
}
});
/* Pass 2: Pure WRITE of all attributes, engraved ellipses, and pointer layer */
var vbAttr = coordSvg.getAttribute('viewBox');
if (vbAttr) {
var nums = vbAttr.trim().split(/[\s,]+/).map(Number);
if (nums.length === 4 && nums.every(isFinite)) {
var extraTop = 540;
coordSvg.setAttribute('viewBox', nums[0] + ' ' + (nums[1] - extraTop) + ' ' + nums[2] + ' ' + (nums[3] + extraTop));
var hAttr = outerSvg.getAttribute('height');
if (hAttr && hAttr.endsWith('px')) {
var oldH = parseFloat(hAttr);
if (oldH > 0) outerSvg.setAttribute('height', Math.round(oldH * ((nums[3] + extraTop) / nums[3])) + 'px');
}
}
}
harmEls.forEach(function (hEl) { hEl.setAttribute('transform', 'translate(0, -430)'); });
var ballCoords = measured.map(function (m) {
if (!m.ok) return { cx: 500, restY: staffTopY - 150, nhCy: staffTopY };
var cx = m.x + m.w * 0.5;
var nhCy = m.y + m.h * 0.5;
var isHollow = Boolean(m.rec && (m.rec.noteType === 'whole' || m.rec.noteType === 'half'));
if (m.nh !== m.nEl) {
var rx = Math.max(105, m.w * 0.46);
var ry = Math.max(76, m.h * 0.38);
var ell = document.createElementNS(SVG_NS, 'ellipse');
ell.setAttribute('cx', cx.toFixed(1));
ell.setAttribute('cy', nhCy.toFixed(1));
ell.setAttribute('rx', rx.toFixed(1));
ell.setAttribute('ry', ry.toFixed(1));
ell.setAttribute('transform', 'rotate(-18 ' + cx.toFixed(1) + ' ' + nhCy.toFixed(1) + ')');
if (isHollow) {
ell.setAttribute('fill', 'none');
ell.setAttribute('stroke', 'currentColor');
ell.setAttribute('stroke-width', '34');
ell.setAttribute('class', 'kp-neume-head is-hollow');
} else {
ell.setAttribute('fill', 'currentColor');
ell.setAttribute('class', 'kp-neume-head');
}
m.nh.textContent = '';
m.nh.appendChild(ell);
}
return { cx: cx, restY: Math.min(staffTopY - 145, m.y - 170), nhCy: nhCy };
});
var layer = document.createElementNS(SVG_NS, 'g');
layer.setAttribute('id', 'hmBallLayer');
layer.style.pointerEvents = 'none';
var ballShadow = document.createElementNS(SVG_NS, 'ellipse');
ballShadow.setAttribute('rx', '128'); ballShadow.setAttribute('ry', '28');
ballShadow.setAttribute('fill', 'rgba(179, 16, 56, 0.14)'); ballShadow.setAttribute('opacity', '0');
layer.appendChild(ballShadow);
var ballOrb = document.createElementNS(SVG_NS, 'g');
ballOrb.innerHTML =
'<path d="M -85 -70 L 85 -70 L 0 55 Z" fill="#b31038"/>' +
'<rect x="-85" y="-102" width="170" height="18" fill="#231f20"/>';
layer.appendChild(ballOrb);
coordSvg.appendChild(layer);
outerSvg.setAttribute('data-hl-mode', 'hl');
activePhraseDom = {
noteEls: noteEls, harmEls: harmEls, ballCoords: ballCoords,
ballOrb: ballOrb, ballAura: null, ballShadow: ballShadow, sylEls: activePhraseDom.sylEls || [],
needsRemount: Boolean(noteEls.length && measured.every(function (m) { return !m.ok; }))
};
positionBouncingBall(0, 0, false);
}
function computeBounceDeform(u, isTieGlide) {
if (isTieGlide) return { sx: 1, sy: 1, squashOffsetY: 0, impactGlow: 0 };
var sx = 1, sy = 1, squashOffsetY = 0, impactGlow = 0;
if (u < 0.14) {
var imp = Math.cos((u / 0.14) * Math.PI * 0.5);
sx = 1 + 0.24 * imp; sy = 1 - 0.22 * imp;
squashOffsetY = 148 * (1 - sy); impactGlow = imp;
} else if (u <= 0.36) {
var reb = Math.sin(((u - 0.14) / 0.22) * Math.PI);
sx = 1 - 0.14 * reb; sy = 1 + 0.19 * reb;
} else if (u > 0.72 && u <= 0.94) {
var fall = Math.sin(((u - 0.72) / 0.22) * Math.PI);
sx = 1 - 0.10 * fall; sy = 1 + 0.13 * fall;
} else if (u > 0.94) {
var pre = (u - 0.94) / 0.06;
var sq = pre * pre;
sx = 1 + 0.24 * sq; sy = 1 - 0.22 * sq;
squashOffsetY = 148 * (1 - sy); impactGlow = sq;
}
return { sx: sx, sy: sy, squashOffsetY: squashOffsetY, impactGlow: impactGlow };
}
function positionBouncingBall(cursorPulse, nextNotePtr, isActivePlay) {
var pts = activePhraseDom.ballCoords;
var orb = activePhraseDom.ballOrb;
var shadow = activePhraseDom.ballShadow;
if (!pts.length || !orb || !appState.compiled) return;
var notes = appState.compiled.notes;
var bx = pts[0].cx, by = pts[0].restY, baseLineY = pts[0].restY;
var sx = 1, sy = 1, squashOffsetY = 0, impactGlow = 0, tiltDeg = 0;
if (!isActivePlay) {
var restIdx = Math.min(pts.length - 1, Math.max(0, nextNotePtr));
bx = pts[restIdx].cx; by = pts[restIdx].restY; baseLineY = by; impactGlow = 0.35;
} else {
var k = 0;
for (var i = 0; i < notes.length; i++) {
if (notes[i].seqPulse <= cursorPulse + 0.001) k = i;
else break;
}
var pt0 = pts[k];
if (k < notes.length - 1) {
var pt1 = pts[k + 1];
var p0 = notes[k].seqPulse, p1 = notes[k + 1].seqPulse;
var span = Math.max(0.05, p1 - p0);
var u = Math.max(0, Math.min(1, (cursorPulse - p0) / span));
bx = pt0.cx + (pt1.cx - pt0.cx) * u;
baseLineY = pt0.restY + (pt1.restY - pt0.restY) * u;
var isTieGlide = notes[k + 1].isTieStop;
var arcH = isTieGlide ? 85 : Math.max(210, Math.min(370, 195 + 80 * span));
by = baseLineY - 4 * arcH * u * (1 - u);
var def = computeBounceDeform(u, isTieGlide);
sx = def.sx; sy = def.sy; squashOffsetY = def.squashOffsetY; impactGlow = def.impactGlow;
var tiltWeight = (u < 0.14) ? (u / 0.14) : (u > 0.94 ? (1 - u) / 0.06 : 1);
tiltDeg = isTieGlide ? 0 : ((0.5 - u) * -16 * tiltWeight);
} else {
var pLast = notes[k].seqPulse;
var spanL = Math.max(0.25, appState.compiled.totalPulses - pLast);
var uL = Math.max(0, Math.min(1, (cursorPulse - pLast) / spanL));
var hopU = Math.min(1, uL * 2.2);
bx = pt0.cx; baseLineY = pt0.restY;
by = pt0.restY - 4 * 145 * hopU * (1 - hopU);
var defL = computeBounceDeform(hopU, false);
sx = defL.sx; sy = defL.sy; squashOffsetY = defL.squashOffsetY; impactGlow = defL.impactGlow;
}
}
orb.setAttribute('transform', 'translate(' + bx.toFixed(1) + ', ' + (by + squashOffsetY).toFixed(1) + ') rotate(' + tiltDeg.toFixed(1) + ') scale(' + sx.toFixed(3) + ', ' + sy.toFixed(3) + ')');
if (shadow) {
var shOp = isActivePlay ? (0.04 + 0.34 * impactGlow) : 0.18;
shadow.setAttribute('cx', bx.toFixed(1));
shadow.setAttribute('cy', (baseLineY + 132).toFixed(1));
shadow.setAttribute('rx', (92 + 54 * (isActivePlay ? impactGlow : 0.35)).toFixed(1));
shadow.setAttribute('ry', (18 + 12 * (isActivePlay ? impactGlow : 0.35)).toFixed(1));
shadow.setAttribute('opacity', shOp.toFixed(3));
}
}
function isPlaying() {
return appState.isHolding || appState.isAutoPlaying;
}
function getCurrentBpm() {
var h = appState.activeHymnDef;
var base = appState.bpmByHymn[appState.hymnKey] != null ? appState.bpmByHymn[appState.hymnKey] : ((h && h.defaultBpm) || 100);
if (appState.loopPhrase && appState.tempoRamp) {
var mult = appState.tempoRampPass === 0 ? 0.80 : (appState.tempoRampPass === 1 ? 0.90 : 1.0);
return Math.max(44, Math.round(base * mult));
}
return base;
}
function getCurrentTranspose() {
return Number(appState.transposeByHymn[appState.hymnKey] || 0);
}
function setTranspose(val) {
var clamped = Math.max(-6, Math.min(6, Math.round(Number(val) || 0)));
appState.transposeByHymn[appState.hymnKey] = clamped;
persist();
if (appState.activeHymnDef) {
loadPhrase(appState.hymnKey, appState.stanzaIdx, appState.phraseIdx, true);
renderSingReader();
}
}
function activeList() {
return appState.activeHymnDef ? audio.activeIdxs(appState.activeHymnDef, appState.stanzaIdx) : [0];
}
function tempoMarkingWord(bpm) {
if (bpm < 66) return 'Largo';
if (bpm < 80) return 'Adagio';
if (bpm < 94) return 'Andante';
if (bpm < 112) return 'Moderato';
if (bpm < 128) return 'Allegretto';
return 'Vivace';
}
function renderKaraokeLyricStrip() {
syncReaderHighlights(false);
}
function syncKaraokeSylHighlight(activeSylIdx) {
if (activeSylIdx === appState.activeSylIdx) return;
appState.activeSylIdx = activeSylIdx;
var sylEls = activePhraseDom.sylEls || [];
for (var i = 0; i < sylEls.length; i++) {
sylEls[i].classList.toggle('is-sung', activeSylIdx >= 0 && i < activeSylIdx);
sylEls[i].classList.toggle('is-current', activeSylIdx >= 0 && i === activeSylIdx);
}
}
function drawRibbonNow(curPitchOk) {
if (!appState.pitchRibbonOpen || !coach || !appState.compiled) return;
coach.renderPitchRibbon(els.pitchCanvas, appState.compiled, appState.cursorPulse, isPlaying(), {
darkMode: appState.theme === 'dark',
curPitchOk: curPitchOk
});
}
function syncAllUi() {
var h = appState.activeHymnDef;
if (!h) return;
var bpm = getCurrentBpm();
var tSemi = getCurrentTranspose();
var keyBadge = appState.compiled ? (' \u00b7 ' + appState.compiled.keyName) : '';
els.dockLabel.textContent = 'Himno ' + h.number + ' \u00b7 Estrofa ' + h.stanzaNums[appState.stanzaIdx] + '/' + h.stanzaNums.length + keyBadge;
els.phrasePill.textContent = 'Frase ' + (appState.phraseIdx + 1) + '/' + activeList().length + (appState.loopPhrase && appState.tempoRamp ? ' \u00b7 ' + (appState.tempoRampPass === 0 ? '80%' : appState.tempoRampPass === 1 ? '90%' : '100%') : '');
els.tempoSlider.value = String(bpm);
els.tempoBpm.textContent = (h.pulseSymbol || '\u266a') + ' = ' + bpm;
els.tempoWord.textContent = tempoMarkingWord(bpm);
els.curBadge.textContent = String(h.number);
els.verseChips.innerHTML = h.stanzaNums.map(function (num, idx) {
return '<button type="button" class="hm-v-chip' + (idx === appState.stanzaIdx ? ' is-active' : '') + '" data-stanza-idx="' + idx + '">' + num + '</button>';
}).join('');
var totalP = appState.compiled ? Math.max(1, appState.compiled.totalPulses) : 1;
var frac = Math.max(0, Math.min(1, appState.cursorPulse / totalP));
els.orbArc.style.strokeDashoffset = (RING_CIRCUM * (1 - frac)).toFixed(2);
if (els.lyricProgFill) els.lyricProgFill.style.transform = 'scaleX(' + frac.toFixed(4) + ')';
if (els.nextLine) els.nextLine.classList.toggle('is-imminent', isPlaying() && frac >= 0.72);
els.transVal.textContent = (tSemi > 0 ? '+' : '') + tSemi + ' st';
els.melSlider.value = String(Math.round(appState.melodyLevel * 100));
els.accSlider.value = String(Math.round(appState.accompLevel * 100));
els.btnFade.classList.toggle('is-active', appState.melodyFade);
els.btnCountIn.classList.toggle('is-active', appState.countInEnabled);
els.btnLoop.classList.toggle('is-active', appState.loopPhrase);
els.btnRamp.classList.toggle('is-active', appState.tempoRamp);
els.btnChords.classList.toggle('is-active', appState.includeChords);
els.btnStudio.classList.toggle('is-active', appState.studioOpen);
els.studioDrawer.hidden = !appState.studioOpen;
if (els.dock) els.dock.classList.toggle('is-studio-open', Boolean(appState.studioOpen));
els.pitchWrap.hidden = !appState.pitchRibbonOpen;
els.btnPitchRibbon.classList.toggle('is-active', appState.pitchRibbonOpen);
els.btnEcho.classList.toggle('is-active', appState.echoMode);
els.btnWait.classList.toggle('is-active', appState.waitMode);
els.btnToggleMic.textContent = (coach && coach.isMicActive()) ? '\ud83c\udf99 Micr\u00f3fono activo' : '\ud83c\udf99 Activar micr\u00f3fono';
syncReaderHighlights(false);
drawRibbonNow(false);
}
function loadPhrase(hymnKey, stanzaIdx, phraseIdx, quickStop) {
if (appState.cueTimer) { clearTimeout(appState.cueTimer); appState.cueTimer = null; }
pendingNoteTimers.forEach(clearTimeout);
pendingNoteTimers.length = 0;
if (quickStop && isPlaying()) stopPlayback(true);
appState.queuedNext = null;
var h = appState.activeHymnDef;
if (!h) return;
var isContinuation = (hymnKey === appState.hymnKey && !quickStop);
var seedSATB = isContinuation ? appState.lastSATB : null;
appState.hymnKey = String(hymnKey);
appState.stanzaIdx = Math.max(0, Math.min(h.stanzaNums.length - 1, stanzaIdx));
var actNow = activeList();
appState.phraseIdx = Math.max(0, Math.min(actNow.length - 1, phraseIdx));
appState.compiled = audio.compilePhraseData(h, appState.hymnKey, actNow[appState.phraseIdx], appState.stanzaIdx, seedSATB, getCurrentTranspose());
appState.cursorPulse = 0;
appState.nextNotePtr = 0;
appState.nextHarmPtr = 0;
appState.nextAccompPtr = 0;
appState.activeNoteIdx = -1;
appState.activeHarmIdx = -1;
appState.activeSylIdx = -1;
appState.lastSATB = appState.compiled.lastSATB || null;
appState.waitHoldMs = 0;
if (coach) coach.clearHistory();
syncEngineAudioSettings();
if (verovioTk) {
prewarmStanzaPhrases(h, appState.hymnKey, appState.stanzaIdx, getCurrentTranspose());
mountPhraseScoreIntoDock(appState.compiled);
}
syncAllUi();
broadcastSync(true);
}
function openHymn(hymnKey, stayInView, opts) {
var k = String(hymnKey);
if (!opts || !opts.keepQueue) {
appState.plActive = false;
appState.plAwaitNext = false;
appState.plToken++;
if (appState.plTimer) { clearTimeout(appState.plTimer); appState.plTimer = null; }
}
if (isPlaying() || appState.isLoadingSamples || appState.isCountingIn) stopPlayback(true);
if (audio && audio.prefetchSampleBytes) audio.prefetchSampleBytes(false);
appState.hymnKey = k;
appState.phraseTransitions.length = 0;
appState.tempoRampPass = 0;
appState.echoPhase = 'idle';
closeSingSearchPop();
addRecent(k);
if (!stayInView) switchView('sing');
els.viewSing.innerHTML = '<div class="hm-reader-card"><p style="font-style:italic;color:var(--hm-muted);">Cargando himno ' + k + '\u2026</p></div>';
return ensureHymnLoaded(k).then(function (doc) {
appState.activeHymnDef = doc;
renderSingReader();
loadPhrase(k, 0, 0, false);
updateUrlDeepLink();
setTimeout(function () { syncDockVisibility(); syncReaderHighlights(true); }, 90);
ensureVerovioLoaded().then(function (tk) {
if (tk && !verovioTk) verovioTk = tk;
else if (!verovioTk && window.verovio && window.verovio.toolkit) {
verovioTk = new window.verovio.toolkit();
}
if (verovioTk && appState.activeHymnDef) {
prewarmStanzaPhrases(appState.activeHymnDef, appState.hymnKey, appState.stanzaIdx, getCurrentTranspose());
mountPhraseScoreIntoDock(appState.compiled);
}
}).catch(function () {});
}).catch(function () {
els.viewSing.innerHTML = '<div class="hm-reader-card"><p>No se pudo cargar el himno ' + escHtml(k) + '.</p></div>';
});
}
function pulseToAudioTime(pulse, bpm) {
return appState.anchorAudioTime + (pulse - appState.anchorPulse) * (60 / bpm);
}
function audioTimeToPulse(audioTime, bpm) {
return appState.anchorPulse + (audioTime - appState.anchorAudioTime) * (bpm / 60);
}
function getNextPhraseTarget(stanzaIdx, phraseIdx) {
var h = appState.activeHymnDef;
if (!h) return null;
if (appState.loopPhrase || appState.echoMode) {
return { stanzaIdx: stanzaIdx, phraseIdx: phraseIdx, isStanzaBreak: false, isLoopRepeat: true };
}
var act = audio.activeIdxs(h, stanzaIdx);
if (phraseIdx + 1 < act.length) {
return { stanzaIdx: stanzaIdx, phraseIdx: phraseIdx + 1, isStanzaBreak: false };
}
if (stanzaIdx + 1 < h.stanzaNums.length) {
return { stanzaIdx: stanzaIdx + 1, phraseIdx: 0, isStanzaBreak: true };
}
return null;
}
function ensureQueuedNext(bpm) {
var target = getNextPhraseTarget(appState.stanzaIdx, appState.phraseIdx);
if (!target || !appState.compiled) { appState.queuedNext = null; return null; }
if (target.isLoopRepeat) return null;
if (appState.queuedNext && appState.queuedNext.stanzaIdx === target.stanzaIdx && appState.queuedNext.phraseIdx === target.phraseIdx) {
return appState.queuedNext;
}
var h = appState.activeHymnDef;
var actNext = audio.activeIdxs(h, target.stanzaIdx);
var nextCompiled = audio.compilePhraseData(h, appState.hymnKey, actNext[target.phraseIdx], target.stanzaIdx, appState.compiled.lastSATB || appState.lastSATB || null, getCurrentTranspose());
if (verovioTk) {
renderSinglePhraseSvgString(verovioTk, nextCompiled);
if (target.isStanzaBreak) setTimeout(function () { prewarmStanzaPhrases(h, appState.hymnKey, target.stanzaIdx, getCurrentTranspose()); }, 0);
}
var gapPulses = target.isStanzaBreak ? STANZA_BREATH_PULSES : 0;
appState.queuedNext = {
hymnKey: appState.hymnKey, stanzaIdx: target.stanzaIdx, phraseIdx: target.phraseIdx,
isStanzaBreak: target.isStanzaBreak, compiled: nextCompiled,
startAudioTime: pulseToAudioTime(appState.compiled.totalPulses + gapPulses, bpm),
nextNotePtr: 0, nextAccompPtr: 0, nextHarmPtr: 0, preScheduledNotes: 0
};
return appState.queuedNext;
}
function scheduleEventsForCompiled(compiled, ptrState, originAudioTime, horizonAudioTime, bpm, opts) {
var ctx = audio.getAudioContext();
if (!compiled || !ctx) return;
var now = ctx.currentTime;
var hDef = appState.activeHymnDef;
var secPerPulse = 60 / bpm;
var horizonPulse = (horizonAudioTime - originAudioTime) / secPerPulse;
var accompList = compiled.accompEvents || [];
while (ptrState.nextAccompPtr < accompList.length) {
var ev = accompList[ptrState.nextAccompPtr];
if (ev.seqPulse > horizonPulse) break;
ptrState.nextAccompPtr++;
if (ev.isChordChange) ptrState.nextHarmPtr = Math.max(ptrState.nextHarmPtr, ev.harmIdx + 1);
if (!appState.includeChords) continue;
var rawBeatAt = originAudioTime + ev.seqPulse * secPerPulse;
if (rawBeatAt < now - 0.30) continue;
var beatAt = Math.max(now + 0.002, rawBeatAt);
var touchesEnd = (ev.seqPulse + (ev.durPulses || 1)) >= compiled.totalPulses - 0.06;
audio.triggerAccompEvent(ev, beatAt, secPerPulse, {
durMult: (touchesEnd && opts.hasFollowingSameStanza) ? 1.08 : 0.995,
pedaled: Boolean(touchesEnd && opts.isStanzaEnd)
});
}
while (ptrState.nextNotePtr < compiled.notes.length) {
var idx = ptrState.nextNotePtr;
var n = compiled.notes[idx];
if (n.seqPulse > horizonPulse) break;
ptrState.nextNotePtr++;
var hNote = audio.humanizeMelodyNote(n, idx, compiled.notes, hDef);
var rawStartAt = originAudioTime + n.seqPulse * secPerPulse + (hNote.microOffsetSec || 0);
if (rawStartAt < now - 0.30) continue;
var startAt = Math.max(now + 0.002, rawStartAt);
var touchesEndN = (n.seqPulse + n.playDurPulses) >= compiled.totalPulses - 0.06;
var playDurSec = Math.max(0.18, n.playDurPulses * secPerPulse * ((touchesEndN && opts.hasFollowingSameStanza) ? 1.08 : 0.995) * (hNote.durMult || 1));
if (!n.isTieStop) {
audio.schedulePianoVoice(n.midi, startAt, playDurSec, hNote.velocity, {
hand: 'rh', voice: 'soprano', pedaled: Boolean(touchesEndN && opts.isStanzaEnd)
});
appState.lastNoteAttackAudioTime = startAt;
appState.lastStruckNoteDurSec = playDurSec;
if (opts.isPreQueue) ptrState.preScheduledNotes++;
}
}
}
function scheduleAudioAhead() {
if (typeof document !== 'undefined' && document.hidden) {
pauseOnFocusLoss();
return;
}
var ctx = audio.getAudioContext();
if (!isPlaying() || !ctx || !appState.compiled) return;
if (appState.waitMode || appState.echoPhase === 'sing') return; 
var now = ctx.currentTime;
var bpm = getCurrentBpm();
var horizonAudioTime = now + AUDIO_LOOKAHEAD_SEC;
var currentOriginTime = pulseToAudioTime(0, bpm);
var nextTarget = getNextPhraseTarget(appState.stanzaIdx, appState.phraseIdx);
scheduleEventsForCompiled(appState.compiled, appState, currentOriginTime, horizonAudioTime, bpm, {
hasFollowingSameStanza: Boolean(nextTarget && !nextTarget.isStanzaBreak && !nextTarget.isLoopRepeat),
isStanzaEnd: Boolean(nextTarget && nextTarget.isStanzaBreak),
isPreQueue: false
});
var horizonPulse = audioTimeToPulse(horizonAudioTime, bpm);
if (nextTarget && !nextTarget.isLoopRepeat && (appState.nextNotePtr >= appState.compiled.notes.length || horizonPulse >= appState.compiled.totalPulses - 0.25)) {
var q = ensureQueuedNext(bpm);
if (q) {
var afterQ = getNextPhraseTarget(q.stanzaIdx, q.phraseIdx);
scheduleEventsForCompiled(q.compiled, q, q.startAudioTime, horizonAudioTime, bpm, {
hasFollowingSameStanza: Boolean(afterQ && !afterQ.isStanzaBreak),
isStanzaEnd: Boolean(afterQ && afterQ.isStanzaBreak),
isPreQueue: true
});
}
}
}
function syncSamplePillUi(st) {
if (!els.samplePill || !audio) return;
var state = (st && st.state) ? st.state : audio.getSampleLoadState();
if (state === 'ready' || state === 'idle') {
els.samplePill.hidden = true;
} else if (state === 'loading') {
var pct = (st && st.totalCount) ? Math.min(99, Math.round((st.loadedCount / Math.min(9, st.totalCount)) * 100)) : 0;
els.samplePill.textContent = pct > 0 ? ('\ud83c\udfb9 Cargando piano ' + pct + '%') : '\ud83c\udfb9 Preparando piano\u2026';
els.samplePill.hidden = false;
} else if (state === 'offline') {
els.samplePill.textContent = '\ud83c\udfb9 Piano sint\u00e9tico (sin red)';
els.samplePill.hidden = false;
}
}
if (audio && audio.onSampleStateChange) {
audio.onSampleStateChange(syncSamplePillUi);
}
function syncPlaybackButtonsUi() {
els.holdBtn.classList.toggle('is-loading-samples', appState.isLoadingSamples);
els.holdBtn.classList.toggle('is-holding', appState.isHolding);
els.holdBtn.classList.toggle('is-auto-playing', !appState.isHolding && appState.isAutoPlaying);
els.holdBtn.classList.toggle('is-breathing', appState.isCountingIn || appState.echoPhase === 'breath');
els.holdBtn.classList.toggle('is-echo-sing', appState.echoPhase === 'sing');
els.autoPlayBtn.classList.toggle('is-playing', appState.isAutoPlaying || (appState.isLoadingSamples && appState.activePointerId == null && !appState.spaceHeld));
els.autoPlayBtn.setAttribute('aria-pressed', appState.isAutoPlaying ? 'true' : 'false');
syncSamplePillUi();
}
function renderVisualFrame() {
var ctx = audio.getAudioContext();
if (!isPlaying() || !ctx || !appState.compiled) return;
var bpm = getCurrentBpm();
var visAudioTime = audio.getVisualAudioTime(ctx);
var visPulse = Math.max(0, audioTimeToPulse(visAudioTime, bpm));
if (appState.waitMode && coach && coach.isMicActive()) {
var notesW = appState.compiled.notes;
var ptr = Math.min(notesW.length - 1, appState.nextNotePtr);
var waitNote = notesW[ptr];
if (waitNote && visPulse >= waitNote.seqPulse + waitNote.durPulses * 0.65) {
var pitchSample = coach.sampleCurrentPitch();
var nowMs = performance.now();
var dtMs = appState.waitHoldLastTs ? (nowMs - appState.waitHoldLastTs) : 16;
appState.waitHoldLastTs = nowMs;
var ok = false;
if (pitchSample && Number.isFinite(pitchSample.midi)) {
var centsW = coach.chromaDiffCents(pitchSample.midi, waitNote.midi);
ok = Math.abs(centsW) <= coach.getToleranceCents();
}
if (ok) {
appState.waitHoldMs += dtMs;
} else {
appState.waitHoldMs = Math.max(0, appState.waitHoldMs - dtMs * 0.5);
}
if (appState.waitHoldMs >= 160) {
appState.waitHoldMs = 0;
if (appState.nextNotePtr + 1 < notesW.length) {
appState.nextNotePtr++;
var nxt = notesW[appState.nextNotePtr];
audio.auditionSingleNote(nxt.midi);
appState.anchorAudioTime = visAudioTime - (nxt.seqPulse * (60 / bpm));
els.orbCaption.textContent = 'Modo Espera \u00b7 Nota ' + (appState.nextNotePtr + 1) + '/' + notesW.length;
} else {
loadPhrase(appState.hymnKey, appState.stanzaIdx, appState.phraseIdx, true);
return;
}
} else {
visPulse = waitNote.seqPulse + waitNote.durPulses * 0.35;
appState.anchorAudioTime = visAudioTime - (visPulse * (60 / bpm));
els.orbCaption.textContent = 'Espera \u00b7 Canta ' + audio.midiToNoteLabel(waitNote.midi);
}
}
}
var nextTarget = getNextPhraseTarget(appState.stanzaIdx, appState.phraseIdx);
var thresh = (nextTarget && nextTarget.isStanzaBreak)
? (appState.compiled.totalPulses + STANZA_BREATH_PULSES)
: appState.compiled.totalPulses;
if (visPulse >= thresh) {
if (appState.echoMode) {
if (appState.echoPhase === 'listen') {
appState.echoPhase = 'breath';
syncPlaybackButtonsUi();
els.orbCaption.textContent = 'Respira\u2026 ahora t\u00fa (Eco)';
audio.releasePianoNaturally();
appState.cueTimer = setTimeout(function () {
appState.cueTimer = null;
if (!isPlaying()) return;
appState.echoPhase = 'sing';
syncEngineAudioSettings();
syncPlaybackButtonsUi();
if (coach) coach.clearHistory();
appState.cursorPulse = 0;
appState.anchorAudioTime = audio.getAudioContext().currentTime + 0.02;
appState.anchorPulse = 0;
appState.activeNoteIdx = -1;
appState.activeSylIdx = -1;
els.orbCaption.textContent = '\ud83c\udfa4 Canta la frase (Eco)';
renderVisualFrame();
}, Math.round((60 / bpm) * 1000));
return;
} else if (appState.echoPhase === 'sing') {
var sum = coach ? coach.summarizeEchoAttempt() : { message: 'Eco completado' };
appState.echoSummary = sum.message;
els.pitchStatus.textContent = sum.message;
appState.echoPhase = 'listen';
syncEngineAudioSettings();
syncPlaybackButtonsUi();
els.orbCaption.textContent = sum.message;
appState.cursorPulse = 0;
appState.nextNotePtr = 0; appState.nextAccompPtr = 0; appState.nextHarmPtr = 0;
appState.anchorAudioTime = ctx.currentTime + 0.85;
appState.anchorPulse = 0;
scheduleAudioAhead();
renderVisualFrame();
return;
}
}
if (nextTarget && nextTarget.isLoopRepeat) {
if (appState.tempoRamp && appState.tempoRampPass < 2) {
appState.tempoRampPass++;
} else if (appState.tempoRamp) {
appState.tempoRampPass = 2;
}
appState.cursorPulse = 0;
appState.nextNotePtr = 0; appState.nextAccompPtr = 0; appState.nextHarmPtr = 0;
appState.activeNoteIdx = -1; appState.activeSylIdx = -1;
appState.anchorAudioTime = ctx.currentTime + 0.08;
appState.anchorPulse = 0;
syncAllUi();
scheduleAudioAhead();
renderVisualFrame();
return;
}
if (!nextTarget) {
if (handlePlaylistHymnEnded()) return;
stopPlayback(false);
els.orbCaption.textContent = 'Himno completado';
return;
}
var q = ensureQueuedNext(bpm);
if (q) {
appState.phraseTransitions.push({
fromStanza: appState.stanzaIdx, fromPhrase: appState.phraseIdx,
toStanza: q.stanzaIdx, toPhrase: q.phraseIdx,
isStanzaBreak: q.isStanzaBreak,
expectedStartAudioTime: Number(q.startAudioTime.toFixed(4)),
audioCtxNow: Number(ctx.currentTime.toFixed(4)),
preScheduledNotes: q.preScheduledNotes
});
if (appState.phraseTransitions.length > 40) appState.phraseTransitions.shift();
if (appState.cueTimer) { clearTimeout(appState.cueTimer); appState.cueTimer = null; }
pendingNoteTimers.forEach(clearTimeout);
pendingNoteTimers.length = 0;
appState.stanzaIdx = q.stanzaIdx;
appState.phraseIdx = q.phraseIdx;
appState.compiled = q.compiled;
appState.lastSATB = q.compiled.lastSATB || null;
appState.anchorAudioTime = q.startAudioTime;
appState.anchorPulse = 0;
appState.nextNotePtr = q.nextNotePtr;
appState.nextAccompPtr = q.nextAccompPtr;
appState.nextHarmPtr = q.nextHarmPtr;
appState.activeNoteIdx = -1; appState.activeHarmIdx = -1; appState.activeSylIdx = -1;
appState.queuedNext = null;
syncEngineAudioSettings();
if (verovioTk) {
prewarmStanzaPhrases(appState.activeHymnDef, appState.hymnKey, appState.stanzaIdx, getCurrentTranspose());
mountPhraseScoreIntoDock(appState.compiled);
}
syncAllUi();
broadcastSync(true);
scheduleAudioAhead();
visAudioTime = audio.getVisualAudioTime(ctx);
visPulse = Math.max(0, audioTimeToPulse(visAudioTime, bpm));
}
}
appState.cursorPulse = visPulse;
var liveProg = Math.max(0, Math.min(1, visPulse / Math.max(1, appState.compiled.totalPulses)));
if (els.lyricProgFill) els.lyricProgFill.style.transform = 'scaleX(' + liveProg.toFixed(4) + ')';
if (els.nextLine) {
var wantImm = liveProg >= 0.72;
if (wantImm !== appState._nextLineImm) {
appState._nextLineImm = wantImm;
els.nextLine.classList.toggle('is-imminent', wantImm);
}
}
var nowPerfMs = typeof performance !== 'undefined' ? performance.now() : Date.now();
if (!appState._lastAtMs || nowPerfMs - appState._lastAtMs >= 65) {
appState._lastAtMs = nowPerfMs;
var archAt = 0.28 + 0.24 * Math.sin(liveProg * Math.PI);
var noteAge = Math.max(0, ctx.currentTime - appState.lastNoteAttackAudioTime);
var isLongHold = appState.lastStruckNoteDurSec > 0.48;
var dwellBloom = isLongHold ? Math.min(0.28, Math.max(0, (noteAge - 0.08) * 0.42)) : 0.04;
var targetAt = Math.max(0.05, Math.min(1.0, archAt + dwellBloom + appState.manualAftertouchOffset));
audio.applyLiveAftertouch(targetAt);
}
var notes = appState.compiled.notes;
var activeK = -1;
for (var i2 = 0; i2 < notes.length; i2++) {
if (notes[i2].seqPulse <= visPulse + 0.002) activeK = i2;
else break;
}
var curPitchOk = Boolean(appState._lastPitchOk);
var micOn = Boolean(coach && coach.isMicActive());
if (micOn && activeK >= 0 && notes[activeK]) {
if (!appState._lastPitchMs || nowPerfMs - appState._lastPitchMs >= 30) {
appState._lastPitchMs = nowPerfMs;
var ps = coach.sampleCurrentPitch();
if (ps && Number.isFinite(ps.midi)) {
var recP = coach.recordPitchSample(visPulse, ps.midi, notes[activeK].midi);
if (recP) {
curPitchOk = recP.ok;
appState._lastPitchOk = curPitchOk;
var dirHint = recP.ok ? '\u2713 Afinado' : (recP.cents < 0 ? '\u2191 Sube un poco' : '\u2193 Baja un poco');
els.pitchStatus.textContent = audio.midiToNoteLabel(ps.midi) + ' \u00b7 ' + dirHint;
}
}
}
} else {
curPitchOk = false;
appState._lastPitchOk = false;
}
if (activeK !== appState.activeNoteIdx) {
var prevK = appState.activeNoteIdx;
appState.activeNoteIdx = activeK;
if (prevK >= 0 && activeK === prevK + 1 && activePhraseDom.noteEls[prevK] && activePhraseDom.noteEls[activeK]) {
activePhraseDom.noteEls[prevK].classList.remove('is-playing');
activePhraseDom.noteEls[prevK].classList.add('is-sung');
activePhraseDom.noteEls[activeK].classList.add('is-playing');
} else {
for (var ni = 0; ni < activePhraseDom.noteEls.length; ni++) {
var nel = activePhraseDom.noteEls[ni];
nel.classList.toggle('is-sung', activeK >= 0 && ni < activeK);
nel.classList.toggle('is-playing', activeK >= 0 && ni === activeK);
}
}
}
if (micOn && activeK >= 0 && activePhraseDom.noteEls[activeK]) {
activePhraseDom.noteEls[activeK].classList.toggle('is-pitch-ok', Boolean(curPitchOk));
}
var targetSyl = (activeK >= 0 && notes[activeK] && notes[activeK].sylTokenIdx >= 0) ? notes[activeK].sylTokenIdx : -1;
syncKaraokeSylHighlight(targetSyl);
var harmonies = appState.compiled.harmonies || [];
var activeH = -1;
for (var ih = 0; ih < harmonies.length; ih++) {
if (harmonies[ih].seqPulse <= visPulse + 0.002) activeH = harmonies[ih].harmIdx;
else break;
}
if (activeH !== appState.activeHarmIdx) {
var prevH = appState.activeHarmIdx;
appState.activeHarmIdx = activeH;
if (prevH >= 0 && activePhraseDom.harmEls[prevH]) activePhraseDom.harmEls[prevH].classList.remove('is-playing');
if (activeH >= 0 && activePhraseDom.harmEls[activeH]) activePhraseDom.harmEls[activeH].classList.add('is-playing');
}
positionBouncingBall(visPulse, activeK >= 0 ? activeK : 0, true);
if (appState.pitchRibbonOpen) drawRibbonNow(curPitchOk);
if (appState.rafId == null) {
appState.rafId = requestAnimationFrame(function () { appState.rafId = null; renderVisualFrame(); });
}
}
function launchSequencerNow(mode, ctx) {
appState.isLoadingSamples = false;
appState.isCountingIn = false;
appState.isHolding = (mode === 'hold');
appState.isAutoPlaying = (mode === 'auto');
appState.queuedNext = null;
appState.anchorAudioTime = ctx.currentTime + 0.045;
appState.anchorPulse = appState.cursorPulse;
appState.activeNoteIdx = -1;
appState.activeHarmIdx = -1;
appState._lastAtMs = 0;
if (appState.echoMode) {
appState.echoPhase = 'listen';
} else {
appState.echoPhase = 'idle';
}
syncEngineAudioSettings();
syncPlaybackButtonsUi();
els.orbCaption.textContent = appState.isHolding ? 'Cantando \u00b7 Soltar pausa' : (appState.echoMode ? 'Escucha la frase\u2026' : 'Reproduciendo \u00b7 Tocar pausa');
requestWakeLock();
if (appState.waitMode && appState.compiled && appState.compiled.notes[0]) {
audio.auditionSingleNote(appState.compiled.notes[0].midi);
}
if (appState.tickIntervalId) clearInterval(appState.tickIntervalId);
appState.tickIntervalId = setInterval(function () {
if (isPlaying()) scheduleAudioAhead();
}, 35);
scheduleAudioAhead();
renderVisualFrame();
broadcastSync(true);
syncPlaylistPlayerUi();
}
function startPlayback(mode) {
if (appState.cueTimer) { clearTimeout(appState.cueTimer); appState.cueTimer = null; }
if (appState.cancelCountIn) { appState.cancelCountIn(); appState.cancelCountIn = null; appState.isCountingIn = false; }
var ctx = audio.unlockAudio();
if (!ctx || !appState.compiled) return;
if (isPlaying()) {
appState.isHolding = (mode === 'hold');
appState.isAutoPlaying = (mode === 'auto');
syncPlaybackButtonsUi();
return;
}
var h = appState.activeHymnDef;
if (appState.nextNotePtr >= appState.compiled.notes.length &&
(appState.activeNoteIdx >= appState.compiled.notes.length - 1 || appState.cursorPulse >= appState.compiled.totalPulses - 0.05)) {
if (appState.phraseIdx + 1 < activeList().length) loadPhrase(appState.hymnKey, appState.stanzaIdx, appState.phraseIdx + 1, false);
else if (appState.stanzaIdx + 1 < h.stanzaNums.length) loadPhrase(appState.hymnKey, appState.stanzaIdx + 1, 0, false);
else loadPhrase(appState.hymnKey, 0, 0, false);
} else if (appState.nextNotePtr > 0 && appState.nextNotePtr < appState.compiled.notes.length) {
var nextPulse = appState.compiled.notes[appState.nextNotePtr].seqPulse;
appState.cursorPulse = nextPulse;
while (appState.nextHarmPtr < appState.compiled.harmonies.length && appState.compiled.harmonies[appState.nextHarmPtr].seqPulse < nextPulse - 0.05) {
appState.nextHarmPtr++;
}
var al = appState.compiled.accompEvents || [];
while (appState.nextAccompPtr < al.length && al[appState.nextAccompPtr].seqPulse < nextPulse - 0.05) {
appState.nextAccompPtr++;
}
}
var myToken = ++appState.launchToken;
var sampleSt = audio.getSampleLoadState ? audio.getSampleLoadState() : 'ready';
var needsWait = (sampleSt !== 'ready' && sampleSt !== 'offline') || ctx.state !== 'running';
if (needsWait) {
appState.isLoadingSamples = true;
syncPlaybackButtonsUi();
els.orbCaption.textContent = sampleSt !== 'ready' ? 'Preparando muestras de piano\u2026' : 'Iniciando audio\u2026';
}
audio.ensurePianoReady(appState.followMuted ? 350 : 2800).then(function (readyCtx) {
if (myToken !== appState.launchToken || !readyCtx || !appState.compiled) return;
if (mode === 'hold' && appState.activePointerId == null && !appState.spaceHeld) {
appState.isLoadingSamples = false;
syncPlaybackButtonsUi();
els.orbCaption.textContent = 'Piano listo \u00b7 Mantener o \u25b6';
return;
}
appState.isLoadingSamples = false;
var atPhraseStart = appState.cursorPulse <= 0.02;
if (appState.countInEnabled && atPhraseStart) {
appState.isCountingIn = true;
syncPlaybackButtonsUi();
els.orbCaption.textContent = 'Respira\u2026 (Entonaci\u00f3n)';
appState.cancelCountIn = audio.scheduleIntonationCadence(appState.compiled, getCurrentBpm(), function (step) {
els.orbCaption.textContent = step === 1 ? 'Respira\u2026 1' : 'Respira\u2026 2';
}, function () {
appState.cancelCountIn = null;
if (myToken === appState.launchToken) launchSequencerNow(mode, readyCtx);
});
return;
}
launchSequencerNow(mode, readyCtx);
});
}
function stopPlayback(quickDamp) {
appState.launchToken++;
appState.isLoadingSamples = false;
if (appState.cancelCountIn) { appState.cancelCountIn(); appState.cancelCountIn = null; }
appState.isCountingIn = false;
var wasHolding = appState.isHolding;
var wasPlaying = isPlaying();
appState.isHolding = false;
appState.isAutoPlaying = false;
appState.echoPhase = 'idle';
appState.queuedNext = null;
syncEngineAudioSettings();
releaseWakeLock();
if (appState.rafId != null) { cancelAnimationFrame(appState.rafId); appState.rafId = null; }
if (appState.tickIntervalId != null) { clearInterval(appState.tickIntervalId); appState.tickIntervalId = null; }
syncPlaybackButtonsUi();
activePhraseDom.noteEls.forEach(function (el) {
if (el.classList.contains('is-playing')) { el.classList.remove('is-playing'); el.classList.add('is-sung'); }
});
activePhraseDom.harmEls.forEach(function (el) { el.classList.remove('is-playing'); });
pendingNoteTimers.forEach(clearTimeout);
pendingNoteTimers.length = 0;
if (appState.compiled) {
var notes = appState.compiled.notes;
var rn = 0;
while (rn < notes.length && notes[rn].seqPulse <= appState.cursorPulse + 0.01) rn++;
appState.nextNotePtr = rn;
var ac = appState.compiled.accompEvents || [];
var ra = 0;
while (ra < ac.length && ac[ra].seqPulse <= appState.cursorPulse + 0.01) ra++;
appState.nextAccompPtr = ra;
var hm = appState.compiled.harmonies || [];
var rh = 0;
while (rh < hm.length && hm[rh].seqPulse <= appState.cursorPulse + 0.01) rh++;
appState.nextHarmPtr = rh;
}
if (quickDamp) {
audio.dampPianoQuickly();
els.orbCaption.textContent = 'Mantener \u00b7 Espacio \u00b7 o \u25b6';
positionBouncingBall(appState.cursorPulse, appState.nextNotePtr, false);
drawRibbonNow(false);
broadcastSync(true);
syncPlaylistPlayerUi();
return;
}
if (wasPlaying) {
audio.releasePianoNaturally();
els.holdBtn.classList.add('is-fading');
setTimeout(function () { els.holdBtn.classList.remove('is-fading'); }, 1050);
if (wasHolding && appState.compiled && appState.nextNotePtr >= appState.compiled.notes.length && !appState.loopPhrase) {
positionBouncingBall(appState.cursorPulse, appState.nextNotePtr, false);
els.orbCaption.textContent = 'Siguiente frase lista';
appState.cueTimer = setTimeout(function () {
appState.cueTimer = null;
if (isPlaying()) return;
var h = appState.activeHymnDef;
if (appState.phraseIdx + 1 < activeList().length) loadPhrase(appState.hymnKey, appState.stanzaIdx, appState.phraseIdx + 1, false);
else if (h && appState.stanzaIdx + 1 < h.stanzaNums.length) loadPhrase(appState.hymnKey, appState.stanzaIdx + 1, 0, false);
}, 420);
} else {
positionBouncingBall(appState.cursorPulse, appState.nextNotePtr, false);
els.orbCaption.textContent = 'En pausa \u00b7 Mantener o \u25b6';
}
}
drawRibbonNow(false);
broadcastSync(true);
syncPlaylistPlayerUi();
}
function setBpm(val) {
var clamped = Math.max(52, Math.min(152, Math.round(Number(val) / 2) * 2));
var ctx = audio.getAudioContext();
if (isPlaying() && ctx) {
var now = ctx.currentTime;
var curP = audioTimeToPulse(now, getCurrentBpm());
appState.anchorAudioTime = now;
appState.anchorPulse = curP;
}
appState.bpmByHymn[appState.hymnKey] = clamped;
persist();
if (appState.queuedNext && appState.queuedNext.nextNotePtr === 0 && appState.compiled) {
var gapP = appState.queuedNext.isStanzaBreak ? STANZA_BREATH_PULSES : 0;
appState.queuedNext.startAudioTime = pulseToAudioTime(appState.compiled.totalPulses + gapP, getCurrentBpm());
}
syncAllUi();
if (isPlaying() && ctx) scheduleAudioAhead();
broadcastSync(true);
}
function switchView(v) {
appState.view = v;
els.viewCatalog.hidden = (v !== 'catalog');
els.viewSing.hidden = (v !== 'sing');
if (els.viewSalterio) els.viewSalterio.hidden = (v !== 'salterio');
els.viewPlaylist.hidden = (v !== 'playlist');
if (els.searchBar) els.searchBar.hidden = (v !== 'catalog' && v !== 'sing');
if (els.searchInput && els.searchInput.value !== appState.query) els.searchInput.value = appState.query;
if (els.searchClear) els.searchClear.hidden = !appState.query;
closeSingSearchPop();
els.tabCatalog.classList.toggle('is-active', v === 'catalog');
els.tabSing.classList.toggle('is-active', v === 'sing');
if (els.tabSalterio) els.tabSalterio.classList.toggle('is-active', v === 'salterio');
els.tabPlaylist.classList.toggle('is-active', v === 'playlist');
if (v !== 'salterio' && window.__CANTATA_SALTERIO__ && typeof window.__CANTATA_SALTERIO__.onHostTabActive === 'function') {
  window.__CANTATA_SALTERIO__.onHostTabActive(false);
}
if (v === 'catalog') {
if (isPlaying()) stopPlayback(false);
renderCatalogView();
} else if (v === 'playlist') {
if (isPlaying() && !appState.plActive && syncState.role !== 'follower') stopPlayback(false);
renderPlaylistView();
} else if (v === 'salterio') {
if (isPlaying()) stopPlayback(true);
if (typeof window.__CANTATA_BOOT_SALTERIO__ === 'function') window.__CANTATA_BOOT_SALTERIO__();
if (window.__CANTATA_SALTERIO__ && typeof window.__CANTATA_SALTERIO__.onHostTabActive === 'function') {
  window.__CANTATA_SALTERIO__.onHostTabActive(true);
}
} else {
syncReaderHighlights();
}
syncDockVisibility();
updateUrlDeepLink();
}
function syncTopUtilityUi() {
var labels = { light: 'Claro', sepia: 'Sepia', dark: 'Noche' };
els.btnTheme.textContent = labels[appState.theme] || '\u2600 Claro';
els.btnLargeMode.classList.toggle('is-active', appState.largeMode);
}
els.tabCatalog.addEventListener('click', function () { switchView('catalog'); });
if (els.searchInput) {
els.searchInput.addEventListener('input', function () {
appState.query = els.searchInput.value;
if (els.searchClear) els.searchClear.hidden = !appState.query;
if (appState.view === 'catalog') {
appState.catalogLimit = 48;
renderCatalogView();
} else if (appState.view === 'sing') {
renderSingSearchPop();
}
});
els.searchInput.addEventListener('focus', function () {
if (appState.view === 'sing' && String(appState.query || '').trim()) {
renderSingSearchPop();
}
});
els.searchInput.addEventListener('keydown', function (ev) {
if (ev.key === 'Escape') {
closeSingSearchPop();
els.searchInput.blur();
return;
}
if (appState.view === 'sing') {
var pop = els.searchPop;
if ((ev.key === 'ArrowDown' || ev.key === 'ArrowUp') && pop && !pop.hidden) {
var items = pop.querySelectorAll('[data-sing-search-hymn]');
if (items.length) {
ev.preventDefault();
var curIdx = -1;
for (var ii = 0; ii < items.length; ii++) {
if (items[ii].classList.contains('is-hi')) { curIdx = ii; items[ii].classList.remove('is-hi'); break; }
}
var nextIdx = ev.key === 'ArrowDown'
? (curIdx + 1) % items.length
: (curIdx <= 0 ? items.length - 1 : curIdx - 1);
items[nextIdx].classList.add('is-hi');
if (typeof items[nextIdx].scrollIntoView === 'function') items[nextIdx].scrollIntoView({ block: 'nearest' });
}
return;
}
if (ev.key === 'Enter') {
ev.preventDefault();
var qTrimS = String(appState.query || '').trim();
if (pop && !pop.hidden) {
var hiEl = pop.querySelector('.hm-search-pop-item.is-hi');
if (hiEl) { jumpFromSingSearch(hiEl.getAttribute('data-sing-search-hymn')); return; }
}
if (/^\d{3,4}$/.test(qTrimS) && appState.indexMap && appState.indexMap[qTrimS]) {
jumpFromSingSearch(qTrimS);
return;
}
var sMatches = computeGlobalSearchMatches(qTrimS);
if (sMatches.length === 1) {
jumpFromSingSearch(sMatches[0]);
} else if (sMatches.length > 1) {
openFullSearchInCatalog();
}
}
} else if (appState.view === 'catalog' && ev.key === 'Enter') {
var qTrimC = String(appState.query || '').trim();
if (/^\d{3,4}$/.test(qTrimC) && appState.indexMap && appState.indexMap[qTrimC]) {
ev.preventDefault();
openHymn(qTrimC);
}
}
});
}
if (els.searchClear) {
els.searchClear.addEventListener('click', function () {
appState.query = '';
if (els.searchInput) { els.searchInput.value = ''; els.searchInput.focus(); }
els.searchClear.hidden = true;
if (appState.view === 'catalog') renderCatalogView();
else closeSingSearchPop();
});
}
if (els.searchPop) {
els.searchPop.addEventListener('click', function (ev) {
var item = ev.target && ev.target.closest && ev.target.closest('[data-sing-search-hymn]');
if (item) {
jumpFromSingSearch(item.getAttribute('data-sing-search-hymn'));
return;
}
if (ev.target && ev.target.closest && ev.target.closest('#hmSingSearchViewAll')) {
openFullSearchInCatalog();
}
});
}
document.addEventListener('click', function (ev) {
if (!els.searchBar || !els.searchPop || els.searchPop.hidden) return;
if (!els.searchBar.contains(ev.target)) closeSingSearchPop();
});
els.tabSing.addEventListener('click', function () {
if (!appState.activeHymnDef) openHymn(appState.hymnKey);
else switchView('sing');
});
if (els.tabSalterio) els.tabSalterio.addEventListener('click', function () { switchView('salterio'); });
els.tabPlaylist.addEventListener('click', function () { switchView('playlist'); });
els.btnFontDown.addEventListener('click', function () {
appState.fontScale = Math.max(0.85, Number((appState.fontScale - 0.08).toFixed(2)));
applyThemeAndScale(); persist();
});
els.btnFontUp.addEventListener('click', function () {
appState.fontScale = Math.min(1.45, Number((appState.fontScale + 0.08).toFixed(2)));
applyThemeAndScale(); persist();
});
els.btnLargeMode.addEventListener('click', function () {
appState.largeMode = !appState.largeMode;
applyThemeAndScale(); syncTopUtilityUi(); persist();
});
els.btnTheme.addEventListener('click', function () {
var order = ['light', 'sepia', 'dark'];
appState.theme = order[(order.indexOf(appState.theme) + 1) % order.length];
applyThemeAndScale(); syncTopUtilityUi(); persist(); drawRibbonNow(false);
});
els.dock.addEventListener('contextmenu', function (ev) { ev.preventDefault(); });
els.dock.addEventListener('dragstart', function (ev) { ev.preventDefault(); });
els.holdBtn.addEventListener('touchstart', function (ev) {
if (audio && typeof audio.unlockAudio === 'function') audio.unlockAudio();
ev.preventDefault();
}, { passive: false });
els.holdBtn.addEventListener('pointerdown', function (ev) {
if (ev.pointerType === 'mouse' && ev.button !== 0) return;
if (audio && typeof audio.unlockAudio === 'function') audio.unlockAudio();
ev.preventDefault();
if (appState.activePointerId != null) return;
appState.activePointerId = ev.pointerId != null ? ev.pointerId : 'mouse';
appState.pressOriginY = ev.clientY;
try { if (els.holdBtn.setPointerCapture && ev.pointerId != null) els.holdBtn.setPointerCapture(ev.pointerId); } catch (_) {}
startPlayback('hold');
});
window.addEventListener('pointermove', function (ev) {
if (appState.activePointerId == null || !appState.isHolding) return;
if (ev.pointerId != null && appState.activePointerId !== 'mouse' && ev.pointerId !== appState.activePointerId) return;
var dy = appState.pressOriginY != null ? (appState.pressOriginY - ev.clientY) : 0;
appState.manualAftertouchOffset = Math.max(-0.32, Math.min(0.45, dy / 65));
});
function finishHold(ev) {
if (appState.activePointerId == null) return;
if (ev && ev.pointerId != null && appState.activePointerId !== 'mouse' && ev.pointerId !== appState.activePointerId) return;
appState.activePointerId = null; appState.pressOriginY = null; appState.manualAftertouchOffset = 0;
if (appState.isHolding || appState.isCountingIn || appState.isLoadingSamples) stopPlayback(false);
}
function finishTouchHoldSafety(ev) {
if (ev && ev.touches && ev.touches.length > 0) return;
if (appState.activePointerId != null && appState.activePointerId !== 'mouse') finishHold(null);
}
window.addEventListener('pointerup', finishHold);
window.addEventListener('pointercancel', finishHold);
window.addEventListener('touchend', finishTouchHoldSafety, { passive: true });
window.addEventListener('touchcancel', finishTouchHoldSafety, { passive: true });
function pauseOnFocusLoss() {
appState.spaceHeld = false;
if (appState.activePointerId != null) {
appState.activePointerId = null;
appState.pressOriginY = null;
appState.manualAftertouchOffset = 0;
}
if (isPlaying() || appState.isCountingIn || appState.isLoadingSamples) {
var ctx = audio.getAudioContext();
if (isPlaying() && ctx && appState.compiled) {
var livePulse = Math.max(0, audioTimeToPulse(audio.getVisualAudioTime(ctx), getCurrentBpm()));
appState.cursorPulse = Math.min(appState.compiled.totalPulses, livePulse);
}
stopPlayback(true);
els.orbCaption.textContent = 'Pausado \u00b7 Pulsa \u25b6 para continuar';
}
}
window.addEventListener('blur', pauseOnFocusLoss);
window.addEventListener('pagehide', pauseOnFocusLoss);
if (typeof document !== 'undefined' && document.addEventListener) {
document.addEventListener('visibilitychange', function () {
if (document.hidden) {
_audioWarmedOnGesture = false;
pauseOnFocusLoss();
}
});
}
els.autoPlayBtn.addEventListener('click', function (ev) {
ev.preventDefault();
if (appState.isAutoPlaying || appState.isCountingIn || appState.isLoadingSamples) stopPlayback(false);
else { startPlayback('auto'); setTimeout(function () { syncReaderHighlights(true); }, 40); }
});
if (els.btnNextHymn) els.btnNextHymn.addEventListener('click', function (ev) {
ev.preventDefault();
if (syncState.role === 'follower' || syncState.role === 'joining') return;
if (appState.plAwaitNext) {
if (appState.plIdx + 1 < appState.playlist.length) playPlaylistIndex(appState.plIdx + 1);
} else {
playlistStepHymn(1);
}
});
els.tempoSlider.addEventListener('input', function (ev) { setBpm(ev.target.value); });
document.getElementById('hmTempoDown').addEventListener('click', function () { setBpm(getCurrentBpm() - 4); });
document.getElementById('hmTempoUp').addEventListener('click', function () { setBpm(getCurrentBpm() + 4); });
els.verseChips.addEventListener('click', function (ev) {
var chip = ev.target.closest('[data-stanza-idx]');
if (chip) { loadPhrase(appState.hymnKey, Number(chip.getAttribute('data-stanza-idx')), 0, true); setTimeout(function () { syncReaderHighlights(true); }, 35); }
});
document.getElementById('hmPrevPhrase').addEventListener('click', function () {
if (appState.phraseIdx > 0) loadPhrase(appState.hymnKey, appState.stanzaIdx, appState.phraseIdx - 1, true);
else if (appState.stanzaIdx > 0) loadPhrase(appState.hymnKey, appState.stanzaIdx - 1, 999, true);
setTimeout(function () { syncReaderHighlights(true); }, 35);
});
document.getElementById('hmNextPhrase').addEventListener('click', function () {
var h = appState.activeHymnDef;
if (appState.phraseIdx + 1 < activeList().length) loadPhrase(appState.hymnKey, appState.stanzaIdx, appState.phraseIdx + 1, true);
else if (h && appState.stanzaIdx + 1 < h.stanzaNums.length) loadPhrase(appState.hymnKey, appState.stanzaIdx + 1, 0, true);
setTimeout(function () { syncReaderHighlights(true); }, 35);
});
els.btnChords.addEventListener('click', function () { appState.includeChords = !appState.includeChords; syncAllUi(); });
els.btnLoop.addEventListener('click', function () { appState.loopPhrase = !appState.loopPhrase; syncAllUi(); });
document.getElementById('hmBtnRestart').addEventListener('click', function () { loadPhrase(appState.hymnKey, appState.stanzaIdx, 0, true); setTimeout(function () { syncReaderHighlights(true); }, 35); });
els.btnStudio.addEventListener('click', function () { appState.studioOpen = !appState.studioOpen; syncAllUi(); syncDockVisibility(); });
els.btnMinimize.addEventListener('click', function () { appState.dockMinimized = !appState.dockMinimized; syncDockVisibility(); });
document.getElementById('hmTransDown').addEventListener('click', function () { setTranspose(getCurrentTranspose() - 1); });
document.getElementById('hmTransUp').addEventListener('click', function () { setTranspose(getCurrentTranspose() + 1); });
document.getElementById('hmTransReset').addEventListener('click', function () { setTranspose(0); });
els.melSlider.addEventListener('input', function () {
appState.melodyLevel = Number(els.melSlider.value) / 100;
syncEngineAudioSettings(); persist();
});
els.accSlider.addEventListener('input', function () {
appState.accompLevel = Number(els.accSlider.value) / 100;
syncEngineAudioSettings(); persist();
});
els.btnFade.addEventListener('click', function () {
appState.melodyFade = !appState.melodyFade;
syncEngineAudioSettings(); persist(); syncAllUi();
});
els.btnCountIn.addEventListener('click', function () {
appState.countInEnabled = !appState.countInEnabled;
persist(); syncAllUi();
});
els.btnRamp.addEventListener('click', function () {
appState.tempoRamp = !appState.tempoRamp;
if (appState.tempoRamp) { appState.loopPhrase = true; appState.tempoRampPass = 0; }
syncAllUi();
});
function refreshMicList() {
if (!coach) return;
coach.listMicDevices().then(function (devs) {
if (!devs.length) { els.micSel.hidden = true; return; }
els.micSel.hidden = false;
els.micSel.innerHTML = devs.map(function (d, i) {
return '<option value="' + escHtml(d.deviceId) + '">' + escHtml(d.label || ('Micr\u00f3fono ' + (i + 1))) + '</option>';
}).join('');
});
}
function ensureMicOptIn() {
if (!coach) return Promise.reject(new Error('M\u00f3dulo vocal no disponible.'));
if (coach.isMicActive()) return Promise.resolve(true);
return coach.startMic(els.micSel.value || '').then(function () {
refreshMicList();
syncAllUi();
return true;
}).catch(function (err) {
els.pitchStatus.textContent = (err && err.message) ? err.message : 'Permiso de micr\u00f3fono necesario.';
throw err;
});
}
els.btnPitchRibbon.addEventListener('click', function () {
appState.pitchRibbonOpen = !appState.pitchRibbonOpen;
syncAllUi();
});
els.btnToggleMic.addEventListener('click', function () {
if (coach && coach.isMicActive()) { coach.stopMic(); syncAllUi(); }
else ensureMicOptIn().catch(function () {});
});
els.tolSel.addEventListener('change', function () {
if (coach) coach.setToleranceMode(els.tolSel.value);
});
els.micSel.addEventListener('change', function () {
if (coach && coach.isMicActive()) coach.startMic(els.micSel.value).catch(function () {});
});
els.btnEcho.addEventListener('click', function () {
appState.echoMode = !appState.echoMode;
if (appState.echoMode) {
appState.pitchRibbonOpen = true;
ensureMicOptIn().catch(function () {});
}
syncAllUi();
});
els.btnWait.addEventListener('click', function () {
appState.waitMode = !appState.waitMode;
if (appState.waitMode) {
appState.pitchRibbonOpen = true;
ensureMicOptIn().catch(function () {});
}
syncAllUi();
});
var rangePoll = null;
function stopRangeCapture() { if (rangePoll) { clearInterval(rangePoll); rangePoll = null; } }
function updateRangeReadout() {
if (appState.vocalRange) {
els.rangeReadout.textContent = 'Tesitura guardada: ' + audio.midiToNoteLabel(appState.vocalRange.minMidi) + ' \u2013 ' + audio.midiToNoteLabel(appState.vocalRange.maxMidi);
} else {
els.rangeReadout.textContent = 'A\u00fan no calibrada \u2014 pulsa paso 1 o 2.';
}
}
function measureRangeEdge(isHigh) {
stopRangeCapture();
ensureMicOptIn().then(function () {
var samples = [];
var endAt = Date.now() + 2200;
els.rangeReadout.textContent = isHigh ? 'Canta una nota AGUDA c\u00f3moda\u2026' : 'Canta una nota GRAVE c\u00f3moda\u2026';
rangePoll = setInterval(function () {
var s = coach.sampleCurrentPitch();
if (s && Number.isFinite(s.midi)) samples.push(Math.round(s.midi));
if (Date.now() >= endAt) {
stopRangeCapture();
if (!samples.length) {
els.rangeReadout.textContent = 'No se capt\u00f3 nota estable \u2014 intenta m\u00e1s cerca del micr\u00f3fono.';
return;
}
samples.sort(function (a, b) { return a - b; });
var picked = samples[Math.floor(samples.length / 2)];
var cur = appState.vocalRange || { minMidi: picked - 6, maxMidi: picked + 6 };
if (isHigh) cur.maxMidi = picked;
else cur.minMidi = picked;
if (cur.minMidi > cur.maxMidi) { var tmp = cur.minMidi; cur.minMidi = cur.maxMidi; cur.maxMidi = tmp; }
appState.vocalRange = cur;
persist();
updateRangeReadout();
if (appState.view === 'sing') renderSingReader();
}
}, 70);
}).catch(function () {
els.rangeReadout.textContent = 'Activa el micr\u00f3fono para medir tu tesitura.';
});
}
els.btnRangeModal.addEventListener('click', function () {
updateRangeReadout();
els.rangeModal.hidden = false;
});
document.getElementById('hmRangeStepLow').addEventListener('click', function () { measureRangeEdge(false); });
document.getElementById('hmRangeStepHigh').addEventListener('click', function () { measureRangeEdge(true); });
document.getElementById('hmRangeClear').addEventListener('click', function () {
stopRangeCapture(); appState.vocalRange = null; persist(); updateRangeReadout();
if (appState.view === 'sing') renderSingReader();
});
document.getElementById('hmRangeClose').addEventListener('click', function () {
stopRangeCapture(); els.rangeModal.hidden = true;
});
els.rangeModal.addEventListener('click', function (ev) {
if (ev.target === els.rangeModal) { stopRangeCapture(); els.rangeModal.hidden = true; }
});
window.addEventListener('keydown', function (ev) {
var tag = (ev.target && ev.target.tagName || '').toUpperCase();
if (tag === 'INPUT' || tag === 'TEXTAREA' || tag === 'SELECT') return;
if (ev.key === '/' && (appState.view === 'catalog' || appState.view === 'sing')) {
ev.preventDefault();
var sIn = els.searchInput || document.getElementById('hmSearchInput');
if (sIn) sIn.focus();
return;
}
if (appState.view !== 'sing') return;
if (ev.code === 'Space' || ev.key === ' ') {
if (ev.ctrlKey || ev.metaKey || ev.altKey) return;
ev.preventDefault();
if (!ev.repeat && !appState.spaceHeld) {
appState.spaceHeld = true;
startPlayback('hold');
}
} else if (ev.key === 'p' || ev.key === 'P') {
ev.preventDefault();
if (appState.isAutoPlaying) stopPlayback(false);
else startPlayback('auto');
} else if (ev.key === 'ArrowRight') {
document.getElementById('hmNextPhrase').click();
} else if (ev.key === 'ArrowLeft') {
document.getElementById('hmPrevPhrase').click();
} else if (ev.key === '[') {
setTranspose(getCurrentTranspose() - 1);
} else if (ev.key === ']') {
setTranspose(getCurrentTranspose() + 1);
}
}, true);
window.addEventListener('keyup', function (ev) {
if ((ev.code === 'Space' || ev.key === ' ') && appState.spaceHeld) {
ev.preventDefault();
appState.spaceHeld = false;
if (!appState.activePointerId && (appState.isHolding || appState.isCountingIn || appState.isLoadingSamples)) stopPlayback(false);
}
}, true);
window.addEventListener('lsb:advent-color-change', function (ev) {
var d = ev && ev.detail;
if (d && (d.adventColor === 'blue' || d.adventColor === 'purple')) {
appState.adventColor = d.adventColor;
applyThemeAndScale();
if (appState.view === 'catalog') renderCatalogView();
}
});
window.__HL_HYMN_APP__ = {
getState: function () { return appState; },
openHymn: openHymn,
switchView: switchView,
getAboutEntry: getAboutEntry,
ensureAboutLoaded: ensureAboutLoaded,
setTranspose: setTranspose,
setBpm: setBpm,
startPlaylistPlayback: startPlaylistPlayback,
playPlaylistIndex: playPlaylistIndex,
playlistStepHymn: playlistStepHymn,
togglePlaylistPlayback: togglePlaylistPlayback,
stopPlaylistPlayback: stopPlaylistPlayback,
setPlaylistMode: setPlaylistMode,
createSyncSession: createSyncSession,
joinSyncSession: joinSyncSession,
leaveSyncSession: leaveSyncSession,
handlePlaylistHymnEnded: handlePlaylistHymnEnded,
buildSyncState: buildSyncState,
getSyncQrUrl: getSyncQrUrl,
renderSyncQr: renderSyncQr,
getSyncState: function () { return syncState; },
normalizeSyncCode: normalizeSyncCode,
formatSyncCode: formatSyncCode
};
window.__HL_PIANO_ENGINE__ = {
compilePhraseData: audio.compilePhraseData,
solvePhraseSATB: audio.solvePhraseSATB,
hasParallelFifthOrOctave: audio.hasParallelFifthOrOctave,
getState: function () { return appState; },
getPhraseTransitions: function () { return appState.phraseTransitions.slice(); },
getMidiLog: audio.getMidiLog
};
applyThemeAndScale();
syncTopUtilityUi();
els.viewCatalog.innerHTML = '<div style="padding:28px;text-align:center;color:var(--hm-muted);">Cargando \u00edndice de 670 himnos\u2026</div>';
loadInitialCatalog().then(function () {
var initialHymn = null;
var qSyncCode = null;
try {
var sp = new URLSearchParams(window.location.search);
var qL = sp.get('lista');
if (qL) {
var parsedL = qL.split(',').map(function (s) { return s.trim(); }).filter(function (s) { return Boolean(appState.indexMap[s]); });
if (parsedL.length) appState.playlist = parsedL;
}
var qH = sp.get('himno');
qSyncCode = sp.get('sync');
if (qH && appState.indexMap[qH]) initialHymn = qH;
else if (window.location.hash) {
var hm = window.location.hash.replace(/^#/, '').replace(/^himno=/, '');
if (appState.indexMap[hm]) initialHymn = hm;
}
} catch (_) {}
els.plBadge.textContent = String(appState.playlist.length);
var idlePrefetch = window.requestIdleCallback || function (cb) { setTimeout(cb, 350); };
idlePrefetch(function () {
if (audio && audio.prefetchSampleBytes) audio.prefetchSampleBytes(false);
});
var spInit = null; try { spInit = new URLSearchParams(window.location.search); } catch (_) {}
var wantSalterio = spInit && (spInit.get('vista') === 'salterio' || spInit.get('psalm') || spInit.get('office'));
if (qSyncCode && normalizeSyncCode(qSyncCode).length === 6) {
switchView('playlist');
joinSyncSession(qSyncCode);
} else if (initialHymn) {
openHymn(initialHymn);
} else if (wantSalterio) {
switchView('salterio');
} else {
switchView('catalog');
}
}).catch(function (err) {
els.viewCatalog.innerHTML = '<div style="padding:24px;color:var(--hm-rubric);">Error al cargar Cantata: ' + escHtml(err && err.message || err) + '</div>';
});
}
if (document.readyState === 'loading') {
document.addEventListener('DOMContentLoaded', bootHimnario);
} else {
bootHimnario();
}
window.addEventListener('mercury:load', bootHimnario);
})();;

/* Cantata — Salterio Audio Bridge */
(function () {
  'use strict';
  var STEP_SEMITONE = { C: 0, D: 2, E: 4, F: 5, G: 7, A: 9, B: 11 };
  var CHORD_INTERVALS = {
    major: [0, 4, 7], '': [0, 4, 7],
    minor: [0, 3, 7], m: [0, 3, 7],
    dominant: [0, 4, 7, 10], '7': [0, 4, 7, 10],
    'minor-seventh': [0, 3, 7, 10], m7: [0, 3, 7, 10],
    'major-sixth': [0, 4, 7, 9], '6': [0, 4, 7, 9],
    'minor-sixth': [0, 3, 7, 9], m6: [0, 3, 7, 9],
    'suspended-fourth': [0, 5, 7], sus4: [0, 5, 7],
    diminished: [0, 3, 6], dim: [0, 3, 6],
    augmented: [0, 4, 8], aug: [0, 4, 8],
    'major-seventh': [0, 4, 7, 11], maj7: [0, 4, 7, 11]
  };
  var STRUM_GAP_SEC = 0.022;
  var activeTimers = new Set();
  var holdRefreshTimer = null;
  var activeStopCallback = null;
  var isPlayingScore = false;
  var playToken = 0;
  var holdToken = 0;

  function hm() { return window.__HM_AUDIO__; }

  function buildChordVoicing(rootPc, kindKey, bassPc) {
    var intervals = CHORD_INTERVALS[kindKey] || CHORD_INTERVALS.major;
    var lowPc = bassPc != null ? bassPc : rootPc;
    var bassMidi = 48 + ((lowPc % 12 + 12) % 12);
    var upper = intervals.map(function (iv) { return 60 + ((rootPc + iv) % 12 + 12) % 12; });
    for (var i = 1; i < upper.length; i++) {
      while (upper[i] <= upper[0]) upper[i] += 12;
    }
    var dedup = [bassMidi];
    for (var j = 0; j < upper.length; j++) {
      if (dedup.indexOf(upper[j]) === -1) dedup.push(upper[j]);
    }
    return dedup;
  }

  function pitchToMidi(step, alter, octave) {
    var base = STEP_SEMITONE[String(step || '').toUpperCase()];
    if (base == null) return null;
    var oct = Number(octave);
    if (!Number.isFinite(oct)) return null;
    return (oct + 1) * 12 + base + (Number(alter) || 0);
  }

  function parseHarmonyNode(node, cursorBeats, harmIndex) {
    var rsEl = node.querySelector('root > root-step');
    var rootStep = rsEl && rsEl.textContent ? rsEl.textContent.trim() : '';
    var raEl = node.querySelector('root > root-alter');
    var rootAlter = Number(raEl ? raEl.textContent : 0) || 0;
    var kindEl = node.querySelector('kind');
    var kindText = kindEl ? (kindEl.getAttribute('text') || '').trim() : '';
    var kindVal = kindEl ? (kindEl.textContent || '').trim() : 'major';
    var bsEl = node.querySelector('bass > bass-step');
    var bassStep = bsEl && bsEl.textContent ? bsEl.textContent.trim() : '';
    var baEl = node.querySelector('bass > bass-alter');
    var bassAlter = Number(baEl ? baEl.textContent : 0) || 0;
    var rootBase = STEP_SEMITONE[String(rootStep || '').toUpperCase()];
    if (rootBase == null) return null;
    var rootPc = ((rootBase + rootAlter) % 12 + 12) % 12;
    var bassBase = bassStep ? STEP_SEMITONE[bassStep.toUpperCase()] : null;
    var bassPc = bassBase != null ? ((bassBase + bassAlter) % 12 + 12) % 12 : null;
    var kLookup = (kindText && CHORD_INTERVALS[kindText]) ? kindText : (CHORD_INTERVALS[kindVal] ? kindVal : 'major');
    var sharpLabel = rootAlter === 1 ? '#' : (rootAlter === -1 ? 'b' : '');
    var bassLabel = bassStep ? ('/' + bassStep + (bassAlter === 1 ? '#' : (bassAlter === -1 ? 'b' : ''))) : '';
    return {
      index: harmIndex,
      label: rootStep + sharpLabel + kindText + bassLabel,
      midiNotes: buildChordVoicing(rootPc, kLookup, bassPc),
      startBeat: cursorBeats
    };
  }

  function parseMusicXmlScore(xmlStr) {
    if (!xmlStr || typeof DOMParser === 'undefined') {
      return { notes: [], harmonies: [], sylTokens: [], isPsalmTone: false, totalBeats: 0 };
    }
    var parser = new DOMParser();
    var doc = parser.parseFromString(xmlStr, 'application/xml');
    var part = doc.querySelector('part');
    if (!part) return { notes: [], harmonies: [], sylTokens: [], isPsalmTone: false, totalBeats: 0 };
    var measures = Array.from(part.querySelectorAll(':scope > measure'));
    var divisions = 4;
    var cursorBeats = 0;
    var hasTimeSig = false;
    var notes = [];
    var harmonies = [];
    var sylTokens = [];
    var openTies = new Map();
    var lastSylIdx = -1;
    measures.forEach(function (m) {
      var mChildren = Array.from(m.children);
      var lastNonChordStartBeat = cursorBeats;
      mChildren.forEach(function (node) {
        var tag = node.tagName ? node.tagName.toLowerCase() : '';
        if (tag === 'attributes') {
          var divEl = node.querySelector('divisions');
          if (divEl && Number(divEl.textContent) > 0) divisions = Number(divEl.textContent);
          if (node.querySelector('time')) hasTimeSig = true;
          return;
        }
        if (tag === 'backup') {
          var bDur = Number((node.querySelector('duration') || {}).textContent || 0);
          cursorBeats = Math.max(0, cursorBeats - bDur / divisions);
          return;
        }
        if (tag === 'forward') {
          var fDur = Number((node.querySelector('duration') || {}).textContent || 0);
          cursorBeats += fDur / divisions;
          return;
        }
        if (tag === 'harmony') {
          var hRec = parseHarmonyNode(node, cursorBeats, harmonies.length);
          if (hRec) harmonies.push(hRec);
          return;
        }
        if (tag === 'note') {
          var isRest = Boolean(node.querySelector('rest'));
          var isChord = Boolean(node.querySelector('chord'));
          var rawDur = Number((node.querySelector('duration') || {}).textContent || divisions);
          var durBeats = Math.max(0.125, rawDur / divisions);
          var startBeat = isChord ? lastNonChordStartBeat : cursorBeats;
          if (!isChord) {
            lastNonChordStartBeat = cursorBeats;
            cursorBeats += durBeats;
          }
          if (isRest) return;
          var stEl = node.querySelector('pitch > step');
          var step = stEl && stEl.textContent ? stEl.textContent.trim() : '';
          var alEl = node.querySelector('pitch > alter');
          var alter = Number(alEl ? alEl.textContent : 0) || 0;
          var ocEl = node.querySelector('pitch > octave');
          var octave = ocEl && ocEl.textContent ? ocEl.textContent.trim() : '';
          var tyEl = node.querySelector('type');
          var noteType = (tyEl && tyEl.textContent ? tyEl.textContent.trim() : '') || 'quarter';
          var midi = pitchToMidi(step, alter, octave);
          if (midi == null) return;
          var tieEls = Array.from(node.querySelectorAll('tie'));
          var tieStart = tieEls.some(function (t) { return t.getAttribute('type') === 'start'; });
          var tieStop = tieEls.some(function (t) { return t.getAttribute('type') === 'stop'; });
          var lyricEl = node.querySelector('lyric');
          var ltEl = lyricEl ? lyricEl.querySelector('text') : null;
          var syEl = lyricEl ? lyricEl.querySelector('syllabic') : null;
          var lyricText = (ltEl && ltEl.textContent ? ltEl.textContent : '').trim();
          var syllabic = (syEl && syEl.textContent ? syEl.textContent : 'single').trim();
          var nIdx = notes.length;
          if (lyricText) {
            sylTokens.push({
              text: lyricText.replace(/_/g, ' ').replace(/\u203f/g, ' '),
              joinPrev: syllabic === 'middle' || syllabic === 'end',
              firstNoteIdx: nIdx
            });
            lastSylIdx = sylTokens.length - 1;
          }
          var noteRec = {
            index: nIdx, midi: midi, step: step, alter: alter, octave: Number(octave),
            noteType: noteType, startBeat: startBeat, durBeats: durBeats, playDurBeats: durBeats,
            isTieStop: tieStop, isChordNote: isChord, sylIdx: lastSylIdx, lyricText: lyricText
          };
          notes.push(noteRec);
          if (tieStop && openTies.has(midi)) {
            var rootIdx = openTies.get(midi);
            notes[rootIdx].playDurBeats += durBeats;
            if (!tieStart) openTies.delete(midi);
          } else if (tieStart) {
            openTies.set(midi, nIdx);
          }
        }
      });
    });
    return { notes: notes, harmonies: harmonies, sylTokens: sylTokens, isPsalmTone: !hasTimeSig, totalBeats: cursorBeats };
  }

  function parsePsalmToneMeasures(xmlStr) {
    if (!xmlStr || typeof DOMParser === 'undefined') return [];
    var parser = new DOMParser();
    var doc = parser.parseFromString(xmlStr, 'application/xml');
    var part = doc.querySelector('part');
    if (!part) return [];
    var measures = Array.from(part.querySelectorAll(':scope > measure'));
    var divisions = 4;
    var globalNoteIdx = 0;
    var globalHarmIdx = 0;
    var out = [];
    measures.forEach(function (m, mIdx) {
      var mChildren = Array.from(m.children);
      var mCursor = 0;
      var lastNonChord = 0;
      var mNotes = [];
      var mHarms = [];
      mChildren.forEach(function (node) {
        var tag = node.tagName ? node.tagName.toLowerCase() : '';
        if (tag === 'attributes') {
          var divEl = node.querySelector('divisions');
          if (divEl && Number(divEl.textContent) > 0) divisions = Number(divEl.textContent);
          return;
        }
        if (tag === 'backup') {
          mCursor = Math.max(0, mCursor - Number((node.querySelector('duration') || {}).textContent || 0) / divisions);
          return;
        }
        if (tag === 'forward') {
          mCursor += Number((node.querySelector('duration') || {}).textContent || 0) / divisions;
          return;
        }
        if (tag === 'harmony') {
          var hRec = parseHarmonyNode(node, mCursor, globalHarmIdx++);
          if (hRec) mHarms.push(hRec);
          return;
        }
        if (tag === 'note') {
          var isRest = Boolean(node.querySelector('rest'));
          var isChord = Boolean(node.querySelector('chord'));
          var rawDur = Number((node.querySelector('duration') || {}).textContent || divisions);
          var durBeats = Math.max(0.125, rawDur / divisions);
          var startBeat = isChord ? lastNonChord : mCursor;
          if (!isChord) {
            lastNonChord = mCursor;
            mCursor += durBeats;
          }
          if (isRest) return;
          var stEl = node.querySelector('pitch > step');
          var step = stEl && stEl.textContent ? stEl.textContent.trim() : '';
          var alEl = node.querySelector('pitch > alter');
          var alter = Number(alEl ? alEl.textContent : 0) || 0;
          var ocEl = node.querySelector('pitch > octave');
          var octave = ocEl && ocEl.textContent ? ocEl.textContent.trim() : '';
          var tyEl = node.querySelector('type');
          var noteType = (tyEl && tyEl.textContent ? tyEl.textContent.trim() : '') || '';
          var midi = pitchToMidi(step, alter, octave);
          if (midi == null) return;
          mNotes.push({
            noteIndex: globalNoteIdx++, midi: midi, step: step, alter: alter,
            octave: Number(octave), noteType: noteType, startBeat: startBeat,
            durBeats: durBeats, playDurBeats: durBeats
          });
        }
      });
      if (!mNotes.length) return;
      var holdNote = mNotes[0];
      var holdCutoff = holdNote.startBeat + holdNote.durBeats;
      var openingHarm = null;
      var relHarms = [];
      mHarms.forEach(function (h) {
        if (!openingHarm && h.startBeat <= holdNote.startBeat + 0.05) {
          openingHarm = h;
        } else {
          relHarms.push({
            harmIndex: h.index, label: h.label, midiNotes: h.midiNotes,
            startBeat: Math.max(0, h.startBeat - holdCutoff)
          });
        }
      });
      var relNotes = mNotes.slice(1).map(function (n) {
        return {
          noteIndex: n.noteIndex, midi: n.midi, step: n.step, alter: n.alter,
          octave: n.octave, noteType: n.noteType || 'quarter',
          startBeat: Math.max(0, n.startBeat - holdCutoff),
          durBeats: n.durBeats, playDurBeats: n.playDurBeats
        };
      });
      var relTotal = Math.max(0.5, mCursor - holdCutoff);
      out.push({
        measureIndex: mIdx,
        hold: {
          midi: holdNote.midi, step: holdNote.step, alter: holdNote.alter, octave: holdNote.octave,
          noteType: holdNote.noteType || 'whole', noteIndex: holdNote.noteIndex,
          chordMidiNotes: openingHarm ? openingHarm.midiNotes : [],
          chordLabel: openingHarm ? openingHarm.label : '',
          harmIndex: openingHarm ? openingHarm.index : -1
        },
        release: { notes: relNotes, harmonies: relHarms, totalBeats: relTotal }
      });
    });
    return out;
  }

  function clearScoreTimers() {
    activeTimers.forEach(function (t) { clearTimeout(t); });
    activeTimers.clear();
    if (holdRefreshTimer) {
      clearTimeout(holdRefreshTimer);
      holdRefreshTimer = null;
    }
  }

  function scheduleSharedVoice(midi, startTime, durationSec, velocity, voiceTag) {
    var a = hm();
    if (!a) return;
    a.schedulePianoVoice(midi, startTime, durationSec, velocity, {
      hand: voiceTag === 'soprano' ? 'rh' : 'lh',
      voice: voiceTag || 'soprano',
      pedaled: false,
      ignoreMix: true
    });
  }

  function stopScore() {
    playToken++;
    holdToken++;
    clearScoreTimers();
    var a = hm();
    if (a) a.dampPianoQuickly();
    isPlayingScore = false;
    if (typeof activeStopCallback === 'function') {
      var cb = activeStopCallback;
      activeStopCallback = null;
      try { cb(); } catch (_) {}
    }
  }

  function playNote(midi, durationSec, velocity) {
    var a = hm();
    if (!a) return;
    a.ensurePianoReady(1500).then(function (ctx) {
      if (!ctx) return;
      scheduleSharedVoice(midi, ctx.currentTime + 0.012, durationSec || 0.78, velocity || 0.82, 'soprano');
    });
  }

  function playChord(midiNotes, durationSec, velocity, strumMs) {
    if (!Array.isArray(midiNotes) || !midiNotes.length) return;
    var a = hm();
    if (!a) return;
    a.ensurePianoReady(1500).then(function (ctx) {
      if (!ctx) return;
      var gapSec = strumMs != null ? (strumMs / 1000) : STRUM_GAP_SEC;
      var baseTime = ctx.currentTime + 0.014;
      var sorted = midiNotes.slice().sort(function (x, y) { return x - y; });
      var vTags = ['bass', 'tenor', 'alto', 'ch4', 'ch5'];
      sorted.forEach(function (m, idx) {
        var v = idx === 0 ? (velocity || 0.62) * 0.92 : (velocity || 0.62) * 0.78;
        scheduleSharedVoice(m, baseTime + idx * gapSec, durationSec || 1.45, v, vTags[idx] || ('ch' + idx));
      });
    });
  }

  function triggerHoldSound(holdData, includeChords, velScale) {
    var a = hm();
    if (!a || !holdData) return;
    var ctx = a.getAudioContext();
    if (!ctx) return;
    var vs = velScale != null ? velScale : 1.0;
    var baseAudioTime = ctx.currentTime + 0.016;
    var holdDurSec = 7.5;
    if (includeChords && Array.isArray(holdData.chordMidiNotes) && holdData.chordMidiNotes.length) {
      var sorted = holdData.chordMidiNotes.slice().sort(function (x, y) { return x - y; });
      var vTags = ['bass', 'tenor', 'alto', 'ch4'];
      sorted.forEach(function (m, j) {
        scheduleSharedVoice(m, baseAudioTime + j * STRUM_GAP_SEC, holdDurSec, (j === 0 ? 0.54 : 0.44) * vs, vTags[j] || ('ch' + j));
      });
    }
    if (Number.isFinite(holdData.midi)) {
      scheduleSharedVoice(holdData.midi, baseAudioTime, holdDurSec, 0.86 * vs, 'soprano');
    }
  }

  function beginHoldNow(measureData, options) {
    var includeChords = options.includeChords !== false;
    triggerHoldSound(measureData.hold, includeChords, 1.0);
    var scheduleRefresh = function () {
      holdRefreshTimer = setTimeout(function () {
        var a = hm();
        if (a) a.releasePianoNaturally();
        triggerHoldSound(measureData.hold, includeChords, 0.72);
        scheduleRefresh();
      }, 6200);
    };
    scheduleRefresh();
    if (typeof options.onNoteStart === 'function' && measureData.hold.noteIndex >= 0) {
      options.onNoteStart(measureData.hold.noteIndex, {
        midi: measureData.hold.midi, step: measureData.hold.step, alter: measureData.hold.alter,
        octave: measureData.hold.octave, noteType: measureData.hold.noteType || 'whole', isHold: true
      });
    }
    if (typeof options.onHarmStart === 'function' && measureData.hold.harmIndex >= 0) {
      options.onHarmStart(measureData.hold.harmIndex);
    }
  }

  function startChantHold(measureData, options) {
    var opts = options || {};
    if (!measureData || !measureData.hold) return;
    var a = hm();
    if (!a) return;
    var myHoldToken = ++holdToken;
    clearScoreTimers();
    a.dampPianoQuickly();
    isPlayingScore = false;
    activeStopCallback = null;
    a.ensurePianoReady(2400).then(function (ctx) {
      if (myHoldToken !== holdToken || !ctx) return;
      beginHoldNow(measureData, opts);
    });
  }

  function releaseChantHold(measureData, options) {
    var opts = options || {};
    holdToken++;
    if (!measureData || !measureData.release) {
      if (typeof opts.onDone === 'function') opts.onDone();
      return 0;
    }
    var a = hm();
    var ctx = a ? a.unlockAudio() : null;
    if (!ctx) {
      if (typeof opts.onDone === 'function') opts.onDone();
      return 0;
    }
    clearScoreTimers();
    a.dampPianoQuickly();
    var includeChords = opts.includeChords !== false;
    var tempoBpm = Number(opts.bpm) > 0 ? Number(opts.bpm) : 96;
    var secPerBeat = 60 / tempoBpm;
    var baseAudioTime = ctx.currentTime + 0.018;
    var rel = measureData.release;
    var maxEndMs = 0;
    rel.notes.forEach(function (n, idx) {
      var isLast = idx === rel.notes.length - 1;
      var startSec = n.startBeat * secPerBeat;
      var visDurSec = Math.max(0.18, n.durBeats * secPerBeat);
      var soundDurSec = visDurSec + (isLast ? 0.55 : 0.08);
      var startMs = Math.round(startSec * 1000);
      var endMs = Math.round((startSec + visDurSec) * 1000);
      if (endMs > maxEndMs) maxEndMs = endMs;
      var noteMeta = {
        midi: n.midi, step: n.step, alter: n.alter, octave: n.octave,
        noteType: n.noteType || 'quarter', isHold: false,
        relIdx: idx, relCount: rel.notes.length, visDurMs: Math.round(visDurSec * 1000)
      };
      scheduleSharedVoice(n.midi, baseAudioTime + startSec, soundDurSec, 0.85, 'soprano');
      if (typeof opts.onNoteStart === 'function') {
        var tOn = setTimeout(function () { activeTimers.delete(tOn); opts.onNoteStart(n.noteIndex, noteMeta); }, startMs);
        activeTimers.add(tOn);
      }
      if (typeof opts.onNoteEnd === 'function') {
        var tOff = setTimeout(function () { activeTimers.delete(tOff); opts.onNoteEnd(n.noteIndex, noteMeta); }, Math.max(startMs + 80, endMs - 15));
        activeTimers.add(tOff);
      }
    });
    if (includeChords && Array.isArray(rel.harmonies)) {
      var vTags = ['bass', 'tenor', 'alto', 'ch4'];
      rel.harmonies.forEach(function (h, hIdx) {
        var isLastH = hIdx === rel.harmonies.length - 1;
        var nextH = rel.harmonies[hIdx + 1];
        var chordEndBeat = nextH ? nextH.startBeat : rel.totalBeats;
        var visDurSec = Math.max(0.35, (chordEndBeat - h.startBeat) * secPerBeat);
        var soundDurSec = isLastH ? Math.max(1.35, visDurSec + 0.55) : visDurSec;
        var startSec = h.startBeat * secPerBeat;
        var startMs = Math.round(startSec * 1000);
        var endMs = Math.round((startSec + visDurSec) * 1000);
        if (endMs > maxEndMs) maxEndMs = endMs;
        var sorted = h.midiNotes.slice().sort(function (x, y) { return x - y; });
        sorted.forEach(function (m, j) {
          scheduleSharedVoice(m, baseAudioTime + startSec + j * STRUM_GAP_SEC, soundDurSec, j === 0 ? 0.56 : 0.46, vTags[j] || ('ch' + j));
        });
        if (typeof opts.onHarmStart === 'function' && h.harmIndex >= 0) {
          var thOn = setTimeout(function () { activeTimers.delete(thOn); opts.onHarmStart(h.harmIndex); }, startMs);
          activeTimers.add(thOn);
        }
        if (typeof opts.onHarmEnd === 'function' && h.harmIndex >= 0) {
          var thOff = setTimeout(function () { activeTimers.delete(thOff); opts.onHarmEnd(h.harmIndex); }, Math.max(startMs + 100, endMs - 15));
          activeTimers.add(thOff);
        }
      });
    }
    var doneDelay = Math.max(320, maxEndMs + 180);
    var tDone = setTimeout(function () {
      activeTimers.delete(tDone);
      if (typeof opts.onDone === 'function') opts.onDone();
    }, doneDelay);
    activeTimers.add(tDone);
    return doneDelay;
  }

  function playScore(scoreData, options) {
    var opts = options || {};
    stopScore();
    if (!scoreData || !scoreData.notes || !scoreData.notes.length) return Promise.resolve();
    var a = hm();
    if (!a) return Promise.resolve();
    var myPlayToken = ++playToken;
    activeStopCallback = opts.onStop || null;
    return a.ensurePianoReady(1800).then(function (ctx) {
      if (myPlayToken !== playToken || !ctx) return;
      var includeChords = opts.includeChords !== false;
      var tempoFactor = Number(opts.tempoFactor) > 0 ? Number(opts.tempoFactor) : 1;
      var tempoBpm = (opts.bpm || (scoreData.isPsalmTone ? 88 : 104)) * tempoFactor;
      var secPerBeat = 60 / tempoBpm;
      isPlayingScore = true;
      var baseAudioTime = ctx.currentTime + 0.04;
      var maxEndMs = 0;
      scoreData.notes.forEach(function (n, idx) {
        var startSec = n.startBeat * secPerBeat;
        var playDurSec = Math.max(0.18, n.playDurBeats * secPerBeat);
        var visDurSec = Math.max(0.16, n.durBeats * secPerBeat);
        var startMs = Math.round(startSec * 1000);
        var endMs = Math.round((startSec + visDurSec) * 1000);
        if (endMs > maxEndMs) maxEndMs = endMs;
        if (!n.isTieStop) {
          scheduleSharedVoice(n.midi, baseAudioTime + startSec, playDurSec * 1.05, 0.84, 'soprano');
        }
        var noteMeta = {
          midi: n.midi, step: n.step, alter: n.alter || 0, octave: n.octave,
          noteType: n.noteType || 'quarter', isHold: false, isAntiphon: true,
          noteIdx: idx, totalNotes: scoreData.notes.length, visDurMs: Math.round(visDurSec * 1000)
        };
        if (typeof opts.onNoteStart === 'function') {
          var tOn = setTimeout(function () { activeTimers.delete(tOn); if (isPlayingScore) opts.onNoteStart(idx, noteMeta); }, startMs);
          activeTimers.add(tOn);
        }
        if (typeof opts.onNoteEnd === 'function') {
          var tOff = setTimeout(function () { activeTimers.delete(tOff); opts.onNoteEnd(idx, noteMeta); }, Math.max(startMs + 80, endMs - 20));
          activeTimers.add(tOff);
        }
      });
      if (includeChords && Array.isArray(scoreData.harmonies) && scoreData.harmonies.length) {
        var vTags = ['bass', 'tenor', 'alto', 'ch4'];
        scoreData.harmonies.forEach(function (h, hIdx) {
          var nextH = scoreData.harmonies[hIdx + 1];
          var chordEndBeat = nextH ? nextH.startBeat : scoreData.totalBeats;
          var chordDurSec = Math.max(0.45, (chordEndBeat - h.startBeat) * secPerBeat);
          var startSec = h.startBeat * secPerBeat;
          var startMs = Math.round(startSec * 1000);
          var endMs = Math.round((startSec + chordDurSec) * 1000);
          if (endMs > maxEndMs) maxEndMs = endMs;
          var sorted = h.midiNotes.slice().sort(function (x, y) { return x - y; });
          sorted.forEach(function (m, j) {
            scheduleSharedVoice(m, baseAudioTime + startSec + j * STRUM_GAP_SEC, chordDurSec * 0.96, j === 0 ? 0.56 : 0.46, vTags[j] || ('ch' + j));
          });
          if (typeof opts.onHarmStart === 'function') {
            var thOn = setTimeout(function () { activeTimers.delete(thOn); if (isPlayingScore) opts.onHarmStart(hIdx); }, startMs);
            activeTimers.add(thOn);
          }
          if (typeof opts.onHarmEnd === 'function') {
            var thOff = setTimeout(function () { activeTimers.delete(thOff); opts.onHarmEnd(hIdx); }, Math.max(startMs + 120, endMs - 20));
            activeTimers.add(thOff);
          }
        });
      }
      var totalDurationMs = maxEndMs + 260;
      var timingInfo = {
        startAudioTime: baseAudioTime, secPerBeat: secPerBeat,
        totalBeats: scoreData.totalBeats, tempoBpm: tempoBpm, totalMs: totalDurationMs
      };
      if (typeof opts.onStart === 'function') {
        try { opts.onStart(totalDurationMs, timingInfo); } catch (_) {}
      }
      var tDone = setTimeout(function () {
        activeTimers.delete(tDone);
        if (myPlayToken === playToken && typeof opts.onComplete === 'function') {
          try { opts.onComplete(); } catch (_) {}
        }
        stopScore();
      }, totalDurationMs);
      activeTimers.add(tDone);
    });
  }

  function scheduleHoldNote(midi, startAt, durSec, velocity) {
    var a = hm();
    if (!a || !Number.isFinite(midi)) return;
    var ctx = a.getAudioContext() || a.unlockAudio();
    if (!ctx) return;
    scheduleSharedVoice(midi, Math.max(ctx.currentTime + 0.002, Number(startAt) || ctx.currentTime), Math.max(0.18, Number(durSec) || 0.4), velocity || 0.84, 'soprano');
  }

  function scheduleHoldChord(midiNotes, startAt, durSec, velocity) {
    if (!Array.isArray(midiNotes) || !midiNotes.length) return;
    var a = hm();
    if (!a) return;
    var ctx = a.getAudioContext() || a.unlockAudio();
    if (!ctx) return;
    var baseAt = Math.max(ctx.currentTime + 0.002, Number(startAt) || ctx.currentTime);
    var sorted = midiNotes.slice().sort(function (x, y) { return x - y; });
    var vel = velocity || 0.54;
    var vTags = ['bass', 'tenor', 'alto', 'ch4'];
    sorted.forEach(function (m, j) {
      var v = j === 0 ? vel * 1.04 : (j === sorted.length - 1 ? vel * 0.90 : vel * 0.76);
      scheduleSharedVoice(m, baseAt + j * STRUM_GAP_SEC, Math.max(0.35, Number(durSec) || 0.8), v, vTags[j] || ('ch' + j));
    });
  }

  function releaseAntiphonVoices(fadeSec) {
    var a = hm();
    if (!a) return;
    if ((fadeSec || 0.95) <= 0.25) a.dampPianoQuickly();
    else a.releasePianoNaturally();
  }

  window.ODPianoPlayer = {
    setInstrument: function () {},
    getInstrument: function () { return (hm() && hm().getEngineSettings().timbre) || 'piano'; },
    getStatus: function () { return (hm() && hm().getSampleLoadState()) || 'idle'; },
    isPlaying: function () { return isPlayingScore; },
    getAudioTime: function () {
      var ctx = hm() && hm().getAudioContext();
      return ctx ? ctx.currentTime : 0;
    },
    getVisualAudioTime: function () {
      var a = hm();
      var ctx = a && a.getAudioContext();
      return (a && ctx) ? a.getVisualAudioTime(ctx) : 0;
    },
    prefetchRawSamples: function () { return hm() ? hm().prefetchSampleBytes(false) : Promise.resolve(); },
    warmupSamples: function () { return hm() ? hm().warmupSamples() : Promise.resolve(); },
    unlockAudio: function () { return hm() ? hm().unlockAudio() : null; },
    ensureSamplesReady: function (t) { return hm() ? hm().ensurePianoReady(t || 1800) : Promise.resolve(); },
    playNote: playNote,
    playChord: playChord,
    scheduleHoldNote: scheduleHoldNote,
    scheduleHoldChord: scheduleHoldChord,
    releaseAntiphonVoices: releaseAntiphonVoices,
    parseMusicXmlScore: parseMusicXmlScore,
    parsePsalmToneMeasures: parsePsalmToneMeasures,
    startChantHold: startChantHold,
    releaseChantHold: releaseChantHold,
    playScore: playScore,
    stopScore: stopScore
  };
})();;

/* Cantata — Salterio Module */
(function () {
'use strict';
var DEFAULT_BIBLIA_KEY = '9cd0b67dc47951024768f9572d8e68b6';
var VEROVIO_URL = 'https://www.verovio.org/javascript/latest/verovio-toolkit-wasm.js';
var CACHE_PREFIX = 'sl_bible_v1:';
var CACHE_MAX_ENTRIES = 40;
var PREF_KEY = 'sl_prefs_v1';
var SEASON_META = {
adviento:     { label: 'Tiempo de Adviento',        color: '#1e3a8a' },
navidad:      { label: 'Tiempo de Navidad',         color: '#b45309' },
epifania:     { label: 'Tiempo de Epifan\u00eda',        color: '#15803d' },
cuaresma:     { label: 'Tiempo de Cuaresma',        color: '#5b21b6' },
semana_santa: { label: 'Semana Santa',              color: '#9b1c31' },
pascua:       { label: 'Tiempo de Pascua',          color: '#b45309' },
pentecostes:  { label: 'Tiempo de Pentecost\u00e9s',     color: '#9b1c31' },
trinidad:     { label: 'Tiempo de la Iglesia',      color: '#15803d' }
};
var MODE_LABELS = {
'modo-01-c':  'Modo 1 (Do)',
'modo-02-em': 'Modo 2 (Mi m)',
'modo-03-g':  'Modo 3 (Sol)',
'modo-04-am': 'Modo 4 (La m)',
'modo-05-a':  'Modo 5 (La)',
'modo-06-d':  'Modo 6 (Re)',
'modo-07-dm': 'Modo 7 (Re m)',
'modo-08-e':  'Modo 8 (Mi)',
'modo-09-am': 'Modo 9 (La m)',
'modo-10-e':  'Modo 10 (Mi)'
};
var CHANT_TEMPOS = {
slow:   { label: 'Lento',  bpm: 78 },
normal: { label: 'Normal', bpm: 94 },
brisk:  { label: '\u00c1gil',   bpm: 110 }
};
var PART_NUMERALS = ['I', 'II', 'III', 'IV'];
var TRANSLATIONS = {
RVR60: { id: 'RVR60', short: 'RVR60', label: 'Reina-Valera 1960', name: 'Reina-Valera 1960',           provider: 'biblia', apiId: 'RVR60', bgCode: 'RVR1960' },
ESV:   { id: 'ESV',   short: 'ESV',   label: 'ESV (English)',     name: 'English Standard Version',    provider: 'bolls',  apiId: 'ESV',   bgCode: 'ESV' },
NASB:  { id: 'NASB',  short: 'NASB',  label: 'NASB (English)',    name: 'New American Standard Bible', provider: 'bolls',  apiId: 'NASB',  bgCode: 'NASB1995' },
NKJV:  { id: 'NKJV',  short: 'NKJV',  label: 'NKJV (English)',    name: 'New King James Version',      provider: 'bolls',  apiId: 'NKJV',  bgCode: 'NKJV' }
};
function isEnglishTranslation(trId) {
return trId === 'ESV' || trId === 'NASB' || trId === 'NKJV';
}
var SPANISH_BOOK_ID = {
'genesis': 1, 'exodo': 2, 'levitico': 3, 'numeros': 4, 'deuteronomio': 5,
'josue': 6, 'jueces': 7, 'rut': 8, '1 samuel': 9, '2 samuel': 10,
'1 reyes': 11, '2 reyes': 12, '1 cronicas': 13, '2 cronicas': 14, 'esdras': 15,
'nehemias': 16, 'ester': 17, 'job': 18, 'salmo': 19, 'salmos': 19,
'proverbios': 20, 'eclesiastes': 21, 'cantares': 22, 'isaias': 23, 'jeremias': 24,
'lamentaciones': 25, 'ezequiel': 26, 'daniel': 27, 'oseas': 28, 'joel': 29,
'amos': 30, 'abdias': 31, 'jonas': 32, 'miqueas': 33, 'nahum': 34,
'habacuc': 35, 'sofonias': 36, 'hageo': 37, 'zacarias': 38, 'malaquias': 39,
'mateo': 40, 'marcos': 41, 'lucas': 42, 'juan': 43, 'hechos': 44,
'romanos': 45, '1 corintios': 46, '2 corintios': 47, 'galatas': 48, 'efesios': 49,
'filipenses': 50, 'colosenses': 51, '1 tesalonicenses': 52, '2 tesalonicenses': 53,
'1 timoteo': 54, '2 timoteo': 55, 'tito': 56, 'filemon': 57, 'hebreos': 58,
'santiago': 59, '1 pedro': 60, '2 pedro': 61, '1 juan': 62, '2 juan': 63,
'3 juan': 64, 'judas': 65, 'apocalipsis': 66
};
var SINGLE_CHAPTER_BOOKS = { 31: true, 57: true, 63: true, 64: true, 65: true };
var GLORIA_PATRI_POINTED =
'Gloria sea al Padre y al | Hijo *\n' +
'y al Esp\u00edritu | Santo;\n' +
'como era al principio, es ahora, y ser\u00e1 | siempre, *\n' +
'por los siglos de los siglos. | Am\u00e9n.';
function doxologySvg() {
return (
'<svg class="od-svg-sym od-svg-doxology" aria-label="Estrofa trinitaria / doxol\u00f3gica" viewBox="0 0 16 16" width="12" height="12" focusable="false">' +
'<polygon points="8,2.1 14.2,13.5 1.8,13.5" fill="none" stroke="currentColor" stroke-width="1.5" stroke-linejoin="round"/>' +
'</svg>'
);
}
function computeEaster(year) {
var a = year % 19;
var b = Math.floor(year / 100);
var c = year % 100;
var d = Math.floor(b / 4);
var e = b % 4;
var f = Math.floor((b + 8) / 25);
var g = Math.floor((b - f + 1) / 3);
var h = (19 * a + b - d - g + 15) % 30;
var i = Math.floor(c / 4);
var k = c % 4;
var l = (32 + 2 * e + 2 * i - h - k) % 7;
var m = Math.floor((a + 11 * h + 22 * l) / 451);
var month = Math.floor((h + l - 7 * m + 114) / 31);
var day = ((h + l - 7 * m + 114) % 31) + 1;
return new Date(year, month - 1, day);
}
function addDays(dateObj, n) {
return new Date(dateObj.getFullYear(), dateObj.getMonth(), dateObj.getDate() + n);
}
function diffDays(a, b) {
var utcA = Date.UTC(a.getFullYear(), a.getMonth(), a.getDate());
var utcB = Date.UTC(b.getFullYear(), b.getMonth(), b.getDate());
return Math.round((utcA - utcB) / 86400000);
}
function getAdvent1(year) {
var xmas = new Date(year, 11, 25);
var dow = xmas.getDay();
var sundayBefore = dow === 0 ? addDays(xmas, -7) : addDays(xmas, -dow);
return addDays(sundayBefore, -21);
}
function pad2(n) {
return n < 10 ? '0' + n : String(n);
}
function formatDateISO(d) {
return d.getFullYear() + '-' + pad2(d.getMonth() + 1) + '-' + pad2(d.getDate());
}
function formatMmDd(d) {
return pad2(d.getMonth() + 1) + '-' + pad2(d.getDate());
}
function parseISODateLocal(isoStr) {
var m = /^(\d{4})-(\d{2})-(\d{2})$/.exec(isoStr || '');
if (!m) return new Date();
return new Date(Number(m[1]), Number(m[2]) - 1, Number(m[3]));
}
function getOfficeForHour(hour) {
if (hour >= 4 && hour < 11)  return 'morning';
if (hour >= 11 && hour < 13) return 'midday';
if (hour >= 13 && hour < 21) return 'evening';
return 'night';
}
function resolveDailySeason(dateObj) {
var y = dateObj.getFullYear();
var m = dateObj.getMonth() + 1;
var d = dateObj.getDate();
var easter = computeEaster(y);
var dEaster = diffDays(dateObj, easter);
var advent1 = getAdvent1(y);
if ((m === 12 && d >= 24) || (m === 1 && d <= 6)) {
return { id: 'navidad', psalmTable: 'navidad', label: (m === 1 && d === 6) ? 'Epifan\u00eda de nuestro Se\u00f1or' : 'Tiempo de Navidad', color: SEASON_META.navidad.color };
}
if (dateObj >= advent1 && (m === 11 || (m === 12 && d <= 23))) {
return { id: 'adviento', psalmTable: 'adviento', label: SEASON_META.adviento.label, color: SEASON_META.adviento.color };
}
if (dEaster >= -46 && dEaster <= -8) {
return { id: 'cuaresma', psalmTable: 'cuaresma', label: SEASON_META.cuaresma.label, color: SEASON_META.cuaresma.color };
}
if (dEaster >= -7 && dEaster <= -1) {
return { id: 'semana_santa', psalmTable: 'cuaresma', label: SEASON_META.semana_santa.label, color: SEASON_META.semana_santa.color };
}
if (dEaster >= 0 && dEaster <= 48) {
return { id: 'pascua', psalmTable: 'pascua', label: SEASON_META.pascua.label, color: SEASON_META.pascua.color };
}
if (dEaster >= 49 && dEaster <= 55) {
return { id: 'pentecostes', psalmTable: 'pascua', label: SEASON_META.pentecostes.label, color: SEASON_META.pentecostes.color };
}
if (dEaster === 56) {
return { id: 'trinidad', psalmTable: 'general', generalWeek: 0, label: 'Sant\u00edsima Trinidad', color: SEASON_META.trinidad.color };
}
if (dEaster > 56) {
var trinWeek = Math.floor((dEaster - 56) / 7) % 4;
return { id: 'trinidad', psalmTable: 'general', generalWeek: trinWeek, label: SEASON_META.trinidad.label, color: SEASON_META.trinidad.color };
}
var epStart = new Date(y, 0, 7);
var epWeek = Math.max(0, Math.floor(diffDays(dateObj, epStart) / 7)) % 4;
return { id: 'epifania', psalmTable: 'general', generalWeek: epWeek, label: SEASON_META.epifania.label, color: SEASON_META.epifania.color };
}
function resolveDailyPsalms(dateObj, office, calendar) {
var season = resolveDailySeason(dateObj);
var dow = dateObj.getDay(); 
var ps = calendar.psalms;
var row = null;
if (season.psalmTable === 'navidad') {
row = ps.navidad[formatMmDd(dateObj)] || ps.general[0][dow];
} else if (season.psalmTable === 'adviento') {
row = ps.adviento[dow];
} else if (season.psalmTable === 'cuaresma') {
row = ps.cuaresma[dow];
} else if (season.psalmTable === 'pascua') {
row = ps.pascua[dow];
} else {
row = ps.general[season.generalWeek || 0][dow];
}
var primary = row.m;
var alt = null;
if (office === 'evening') {
primary = row.v[0];
alt = row.v[1];
} else if (office === 'night') {
primary = row.v[1];
}
return { primary: primary, alt: alt, all: row, season: season };
}
var ABBREV_TO_BOOK = {
'gn': 'G\u00e9nesis', 'ex': '\u00c9xodo', 'lv': 'Lev\u00edtico', 'nm': 'N\u00fameros', 'dt': 'Deuteronomio',
'jos': 'Josu\u00e9', 'jue': 'Jueces', 'rt': 'Rut', '1 s': '1 Samuel', '2 s': '2 Samuel',
'1 r': '1 Reyes', '2 r': '2 Reyes', '1 cr': '1 Cr\u00f3nicas', '2 cr': '2 Cr\u00f3nicas',
'esd': 'Esdras', 'neh': 'Nehem\u00edas', 'est': 'Ester', 'job': 'Job', 'sal': 'Salmos',
'pr': 'Proverbios', 'ec': 'Eclesiast\u00e9s', 'cnt': 'Cantares', 'is': 'Isa\u00edas',
'jer': 'Jerem\u00edas', 'lm': 'Lamentaciones', 'ez': 'Ezequiel', 'dn': 'Daniel',
'os': 'Oseas', 'jl': 'Joel', 'am': 'Am\u00f3s', 'abd': 'Abd\u00edas', 'jon': 'Jon\u00e1s',
'miq': 'Miqueas', 'nah': 'Nah\u00fam', 'hab': 'Habacuc', 'sof': 'Sofon\u00edas',
'hag': 'Hageo', 'zac': 'Zacar\u00edas', 'mal': 'Malaqu\u00edas',
'mt': 'Mateo', 'mc': 'Marcos', 'lc': 'Lucas', 'jn': 'Juan', 'hch': 'Hechos',
'ro': 'Romanos', '1 co': '1 Corintios', '2 co': '2 Corintios', 'ga': 'G\u00e1latas',
'ef': 'Efesios', 'flp': 'Filipenses', 'col': 'Colosenses',
'1 ts': '1 Tesalonicenses', '2 ts': '2 Tesalonicenses',
'1 tm': '1 Timoteo', '2 tm': '2 Timoteo', '1 ti': '1 Timoteo', '2 ti': '2 Timoteo',
'tit': 'Tito', 'flm': 'Filem\u00f3n', 'heb': 'Hebreos', 'stg': 'Santiago',
'1 p': '1 Pedro', '2 p': '2 Pedro', '1 jn': '1 Juan', '2 jn': '2 Juan', '3 jn': '3 Juan',
'jud': 'Judas', 'ap': 'Apocalipsis'
};
function normalizeRefForApi(refStr) {
if (!refStr) return [];
var clean = String(refStr).split(/\s+o\s+/i)[0].replace(/[\u2013\u2014]/g, '-').replace(/\s+/g, ' ').trim();
var semiParts = clean.split(/\s*;\s*/).filter(Boolean);
var queries = [];
var currentBook = '';
for (var i = 0; i < semiParts.length; i++) {
var part = semiParts[i].trim();
var bookMatch = /^((?:[123]\s+)?[A-Za-z\u00c1\u00c9\u00cd\u00d3\u00da\u00dc\u00d1\u00e1\u00e9\u00ed\u00f3\u00fa\u00fc\u00f1]+(?:\s+de\s+[A-Za-z\u00c1\u00c9\u00cd\u00d3\u00da\u00dc\u00d1\u00e1\u00e9\u00ed\u00f3\u00fa\u00fc\u00f1]+)?)\s+(.+)$/.exec(part);
var rest = part;
if (bookMatch) {
var abKey = stripAccentsLower(bookMatch[1]);
currentBook = ABBREV_TO_BOOK[abKey] || bookMatch[1];
rest = bookMatch[2];
}
if (!currentBook) continue;
rest = rest
.replace(/(\d+)[abc]\b/gi, '$1')
.replace(/:\s*\(([^)]+)\)\s*(\d+)/g, ':$1, $2')
.replace(/\(([^)]+)\)/g, ', $1')
.replace(/(\d+:)\s*,\s*/g, '$1')
.replace(/(\d)\s+(?=\d)/g, '$1, ')
.replace(/^\s*,\s*/, '')
.trim();
var commaParts = rest.split(/\s*,\s*/).filter(Boolean);
var currentChap = '';
for (var j = 0; j < commaParts.length; j++) {
var seg = commaParts[j].trim().replace(/(\d+)[abc]\b/gi, '$1');
var chapMatch = /^(\d+):(.+)$/.exec(seg);
if (chapMatch) {
currentChap = chapMatch[1];
queries.push(currentBook + ' ' + seg);
var endChap = /^\d+-(\d+):\d+/.exec(chapMatch[2]);
if (endChap) currentChap = endChap[1];
} else if (currentChap && /^\d+(?:-\d+(?::\d+)?)?$/.test(seg)) {
var rangeCross = /^\d+-(\d+):/.exec(seg);
queries.push(currentBook + ' ' + currentChap + ':' + seg);
if (rangeCross) currentChap = rangeCross[1];
} else {
queries.push(currentBook + ' ' + seg);
}
}
}
return queries;
}
function escapeHtml(str) {
return String(str == null ? '' : str)
.replace(/&/g, '&amp;')
.replace(/</g, '&lt;')
.replace(/>/g, '&gt;')
.replace(/"/g, '&quot;');
}
function formatPointed(str, showPointing) {
if (!str) return '';
if (!showPointing) {
var unpointed = str.replace(/-\s*\|\s*/g, '').replace(/[|*]/g, '').replace(/[ \t]+/g, ' ').replace(/ \n/g, '\n');
return escapeHtml(unpointed);
}
return escapeHtml(str).replace(/(\||\*)/g, '<span class="od-pmark">$1</span>');
}
function splitPointedHalfVerse(lineStr, showPointing) {
var line = String(lineStr || '').trim();
var barIdx = line.indexOf('|');
var before, after;
if (barIdx >= 0) {
before = line.slice(0, barIdx);
after = line.slice(barIdx + 1);
if (showPointing) {
return {
holdHtml: escapeHtml(before),
releaseHtml: '<span class="od-pmark">|</span>' + formatPointed(after, true)
};
}
var cleanBefore = before.replace(/[ \t]+$/, '');
var cleanAfter = after.replace(/^\s+/, '').replace(/\*/g, '').replace(/[ \t]+/g, ' ');
if (cleanBefore.slice(-1) === '-') {
cleanBefore = cleanBefore.slice(0, -1);
} else if (cleanBefore && cleanAfter) {
cleanBefore += ' ';
}
return {
holdHtml: escapeHtml(cleanBefore),
releaseHtml: escapeHtml(cleanAfter)
};
}
var stripped = showPointing ? line : line.replace(/\*/g, '').replace(/[ \t]+/g, ' ');
var words = stripped.split(/\s+/);
if (words.length >= 3) {
var pivot = words.length - 2;
return {
holdHtml: escapeHtml(words.slice(0, pivot).join(' ') + ' '),
releaseHtml: formatPointed(words.slice(pivot).join(' '), showPointing)
};
}
return {
holdHtml: formatPointed(stripped, showPointing),
releaseHtml: ''
};
}
function parseVerseSet(verseRangeStr) {
if (!verseRangeStr) return null;
var colonIdx = verseRangeStr.indexOf(':');
if (colonIdx < 0) return null;
var after = verseRangeStr.slice(colonIdx + 1).replace(/[()]/g, ',');
var set = {};
var any = false;
after.replace(/(\d+)\s*[\u2013-]\s*(\d+)|(\d+)/g, function (_, a, b, s) {
if (a && b) {
var start = Number(a);
var end = Number(b);
if (end >= start && end - start <= 176) {
for (var v = start; v <= end; v++) set[v] = true;
any = true;
}
} else if (s) {
set[Number(s)] = true;
any = true;
}
return '';
});
return any ? set : null;
}
function resolvePsalmSlug(psalmRef, psalterIndex) {
var str = String(psalmRef || '').trim();
var m = /^(\d+)(?::(.+))?$/.exec(str);
if (!m) return null;
var num = Number(m[1]);
var rangePart = m[2] || '';
if (num === 119) {
var vStartMatch = /^(\d+)/.exec(rangePart);
var vStart = vStartMatch ? Number(vStartMatch[1]) : 1;
if (vStart <= 8) return 'salmo-119-001';
if (vStart <= 16) return 'salmo-119-009';
if (vStart >= 33 && vStart <= 40) return 'salmo-119';
if (vStart >= 105 && vStart <= 112) return 'salmo-119-105';
if (vStart >= 129 && vStart <= 136) return 'salmo-119-129';
if (vStart >= 145 && vStart <= 152) return 'salmo-119-145';
return null; 
}
var pad = num < 10 ? '00' + num : (num < 100 ? '0' + num : String(num));
var slug = 'salmo-' + pad;
return (psalterIndex && psalterIndex[slug]) ? slug : null;
}
function psalmCoversRequestedRange(psalmDoc, requestedRef) {
var requestedSet = parseVerseSet(requestedRef);
var avail = {};
var minV = Infinity;
var maxV = 0;
var blocks = psalmDoc.b || [];
for (var i = 0; i < blocks.length; i++) {
var blk = blocks[i];
if (blk[0] !== 'a' && blk[0] != null) {
var vn = Number(blk[0]);
avail[vn] = true;
if (vn < minV) minV = vn;
if (vn > maxV) maxV = vn;
}
}
if (requestedSet) {
var keys = Object.keys(requestedSet);
for (var k = 0; k < keys.length; k++) {
if (!avail[keys[k]]) return { coversAll: false, partialSalterio: minV > 1 || maxV > 0, minV: minV, maxV: maxV };
}
return { coversAll: true, partialSalterio: false, minV: minV, maxV: maxV };
}
if (minV > 1 && isFinite(minV)) {
return { coversAll: false, partialSalterio: true, minV: minV, maxV: maxV };
}
return { coversAll: true, partialSalterio: false, minV: minV, maxV: maxV };
}
var CLASSIC_PSALM_SLUGS = [
'salmo-001', 'salmo-019', 'salmo-023', 'salmo-027',
'salmo-046', 'salmo-051', 'salmo-084', 'salmo-090',
'salmo-091', 'salmo-100', 'salmo-103', 'salmo-118',
'salmo-121', 'salmo-130', 'salmo-139', 'salmo-150'
];
var CLASSIC_PSALM_SET = {};
for (var csi = 0; csi < CLASSIC_PSALM_SLUGS.length; csi++) {
CLASSIC_PSALM_SET[CLASSIC_PSALM_SLUGS[csi]] = true;
}
function getPsalmSortTuple(slug) {
var m = /^salmo-(\d+)(?:-(\d+))?$/.exec(String(slug || ''));
if (!m) return [9999, 0];
var num = Number(m[1]);
var sub = m[2] ? Number(m[2]) : (slug === 'salmo-119' ? 33 : 1);
return [num, sub];
}
function sortPsalmSlugs(slugs) {
return (slugs || []).slice().sort(function (a, b) {
var ta = getPsalmSortTuple(a);
var tb = getPsalmSortTuple(b);
if (ta[0] !== tb[0]) return ta[0] - tb[0];
if (ta[1] !== tb[1]) return ta[1] - tb[1];
return a < b ? -1 : (a > b ? 1 : 0);
});
}
function extractPsalmIncipit(doc) {
var blocks = (doc && (doc.b || doc.blocks)) || [];
for (var i = 0; i < blocks.length; i++) {
var blk = blocks[i];
if (Array.isArray(blk) && blk.length >= 2 && blk[0] !== 'a') {
var firstLn = String(blk[1] || '').split('\n')[0];
var clean = firstLn.replace(/-\s*\|\s*/g, '').replace(/[|*]/g, '').replace(/\s+/g, ' ').trim();
if (clean.length > 72) clean = clean.slice(0, 69).replace(/\s+$/, '') + '...';
return clean;
}
}
return '';
}
function getPsalmTileLabel(slug) {
var t = getPsalmSortTuple(slug);
return {
main: String(t[0] || ''),
sub: t[0] === 119 ? String(t[1]) : ''
};
}
function filterPsalms(psalterIndex, opts) {
if (!psalterIndex) return [];
var o = opts || {};
var tab = o.tab || 'all';
var modeFilter = o.modeFilter || '';
var qNorm = stripAccentsLower(o.query || '');
var qNum = /^\d+$/.test(qNorm) ? Number(qNorm) : null;
var favs = o.favoritesSet || {};
var today = o.todaySlugs || {};
var allSlugs = sortPsalmSlugs(Object.keys(psalterIndex));
var out = [];
for (var i = 0; i < allSlugs.length; i++) {
var slug = allSlugs[i];
var meta = psalterIndex[slug];
if (!meta) continue;
if (tab === 'antiphon' && !meta.a) continue;
if (tab === 'favorites' && !favs[slug]) continue;
if (tab === 'classics' && !CLASSIC_PSALM_SET[slug]) continue;
if (tab === 'today' && !today[slug]) continue;
if (tab === 'modes' && modeFilter && meta.m !== modeFilter) continue;
if (qNorm) {
var tuple = getPsalmSortTuple(slug);
var modeStr = MODE_LABELS[meta.m] || meta.m || '';
var hay = stripAccentsLower(
tuple[0] + ' ' + (meta.t || '') + ' ' + (meta.inc || '') + ' ' + (meta.at || '') + ' ' + modeStr
);
if (qNum !== null) {
if (tuple[0] !== qNum && hay.indexOf(qNorm) === -1) continue;
} else if (hay.indexOf(qNorm) === -1) {
continue;
}
}
out.push(slug);
}
return out;
}
async function decodeGzipBase64Json(b64) {
if (!b64) return null;
if (typeof DecompressionStream === 'undefined') return null;
var bin = atob(b64);
var bytes = new Uint8Array(bin.length);
for (var i = 0; i < bin.length; i++) bytes[i] = bin.charCodeAt(i);
var ds = new DecompressionStream('gzip');
var stream = new Blob([bytes]).stream().pipeThrough(ds);
var text = await new Response(stream).text();
return JSON.parse(text);
}
function getCachedBible(passageKey) {
try {
var raw = localStorage.getItem(CACHE_PREFIX + passageKey);
if (!raw) return null;
var parsed = JSON.parse(raw);
return parsed && typeof parsed.html === 'string' ? parsed.html : null;
} catch (_) {
return null;
}
}
function setCachedBible(passageKey, html) {
try {
var keys = [];
for (var i = 0; i < localStorage.length; i++) {
var k = localStorage.key(i);
if (k && k.indexOf(CACHE_PREFIX) === 0) keys.push(k);
}
if (keys.length >= CACHE_MAX_ENTRIES) {
var oldestKey = null;
var oldestTs = Infinity;
for (var j = 0; j < keys.length; j++) {
try {
var item = JSON.parse(localStorage.getItem(keys[j]));
if (!item || (item.ts || 0) < oldestTs) {
oldestTs = (item && item.ts) || 0;
oldestKey = keys[j];
}
} catch (_) {
oldestKey = keys[j];
break;
}
}
if (oldestKey) localStorage.removeItem(oldestKey);
}
localStorage.setItem(CACHE_PREFIX + passageKey, JSON.stringify({ ts: Date.now(), html: html }));
} catch (_) {}
}
function sanitizeBibleHtml(rawHtml) {
var doc = new DOMParser().parseFromString(rawHtml || '', 'text/html');
var bad = doc.querySelectorAll('script, style, iframe, object, embed, link');
for (var i = 0; i < bad.length; i++) bad[i].remove();
var all = doc.body.querySelectorAll('*');
for (var j = 0; j < all.length; j++) {
all[j].removeAttribute('style');
all[j].removeAttribute('class');
var attrs = all[j].attributes;
for (var a = attrs.length - 1; a >= 0; a--) {
if (attrs[a].name.indexOf('on') === 0) all[j].removeAttribute(attrs[a].name);
}
}
return doc.body.innerHTML.replace(/<\/sup>\s+/gi, '</sup>');
}
function stripAccentsLower(str) {
return String(str || '').normalize('NFD').replace(/[\u0300-\u036f]/g, '').toLowerCase().replace(/\s+/g, ' ').trim();
}
function parseQueryForBolls(query) {
var m = /^((?:[123]\s+)?[A-Za-z\u00c1\u00c9\u00cd\u00d3\u00da\u00dc\u00d1\u00e1\u00e9\u00ed\u00f3\u00fa\u00fc\u00f1]+(?:\s+de\s+[A-Za-z\u00c1\u00c9\u00cd\u00d3\u00da\u00dc\u00d1\u00e1\u00e9\u00ed\u00f3\u00fa\u00fc\u00f1]+)?)\s+(.+)$/.exec(String(query || '').trim());
if (!m) return null;
var bookId = SPANISH_BOOK_ID[stripAccentsLower(m[1])];
if (!bookId) return null;
var rest = m[2].replace(/[\u2013\u2014]/g, '-').trim();
var cStart, vStart, cEnd, vEnd;
var rMatch = /^(\d+):(\d+)-(\d+):(\d+)$/.exec(rest);
if (rMatch) {
cStart = Number(rMatch[1]); vStart = Number(rMatch[2]);
cEnd   = Number(rMatch[3]); vEnd   = Number(rMatch[4]);
} else if ((rMatch = /^(\d+):(\d+)-(\d+)$/.exec(rest))) {
cStart = Number(rMatch[1]); vStart = Number(rMatch[2]);
cEnd   = cStart;            vEnd   = Number(rMatch[3]);
} else if ((rMatch = /^(\d+):(\d+)$/.exec(rest))) {
cStart = Number(rMatch[1]); vStart = Number(rMatch[2]);
cEnd   = cStart;            vEnd   = vStart;
} else if ((rMatch = /^(\d+)-(\d+)$/.exec(rest))) {
if (SINGLE_CHAPTER_BOOKS[bookId]) {
cStart = 1; vStart = Number(rMatch[1]);
cEnd   = 1; vEnd   = Number(rMatch[2]);
} else {
cStart = Number(rMatch[1]); vStart = 1;
cEnd   = Number(rMatch[2]); vEnd   = 999;
}
} else if ((rMatch = /^(\d+)$/.exec(rest))) {
cStart = Number(rMatch[1]); vStart = 1;
cEnd   = cStart;            vEnd   = 999;
} else {
return null;
}
var slices = [];
for (var ch = cStart; ch <= cEnd; ch++) {
slices.push({
bookId: bookId,
chapter: ch,
startVerse: ch === cStart ? vStart : 1,
endVerse: ch === cEnd ? vEnd : 999
});
}
return slices;
}
var bollsChapterCache = {};
async function fetchBollsChapter(apiId, bookId, chapter) {
var ck = apiId + ':' + bookId + ':' + chapter;
if (bollsChapterCache[ck]) return bollsChapterCache[ck];
var url = 'https://bolls.life/get-chapter/' + encodeURIComponent(apiId) + '/' + bookId + '/' + chapter + '/';
var ctrl = typeof AbortController !== 'undefined' ? new AbortController() : null;
var timer = ctrl ? setTimeout(function () { ctrl.abort(); }, 10000) : null;
var p = fetch(url, ctrl ? { signal: ctrl.signal } : undefined)
.then(function (res) {
if (!res.ok) throw new Error('HTTP ' + res.status);
return res.json();
})
.finally(function () {
if (timer) clearTimeout(timer);
});
bollsChapterCache[ck] = p;
try {
return await p;
} catch (err) {
delete bollsChapterCache[ck];
throw err;
}
}
async function fetchBollsQuery(query, apiId) {
var slices = parseQueryForBolls(query);
if (!slices || !slices.length) throw new Error('Referencia no soportada: ' + query);
var chapters = await Promise.all(slices.map(function (sl) {
return fetchBollsChapter(apiId, sl.bookId, sl.chapter);
}));
var htmlParts = [];
for (var i = 0; i < slices.length; i++) {
var sl = slices[i];
var verses = Array.isArray(chapters[i]) ? chapters[i] : [];
var segText = [];
for (var v = 0; v < verses.length; v++) {
var row = verses[v];
if (!row || row.verse < sl.startVerse || row.verse > sl.endVerse) continue;
var cleanTxt = String(row.text || '')
.replace(/<S>\d+<\/S>/gi, '')
.replace(/<br\s*\/?>/gi, ' ')
.replace(/\s+/g, ' ')
.trim();
if (cleanTxt) {
segText.push('<sup>' + row.verse + '</sup>' + cleanTxt);
}
}
if (segText.length) {
htmlParts.push('<p>' + sanitizeBibleHtml(segText.join(' ')) + '</p>');
}
}
if (!htmlParts.length) throw new Error('Respuesta vac\u00eda');
return htmlParts.join('');
}
async function fetchSingleBibleQuery(query, translationId, proxyUrl, apiKey) {
var tr = TRANSLATIONS[translationId] || TRANSLATIONS.RVR60;
var cacheKey = tr.id + ':' + query;
var cached = getCachedBible(cacheKey);
if (cached !== null) return cached;
if (tr.provider === 'bolls') {
var bollsHtml = await fetchBollsQuery(query, tr.apiId);
setCachedBible(cacheKey, bollsHtml);
return bollsHtml;
}
var url;
if (proxyUrl) {
url = proxyUrl + (proxyUrl.indexOf('?') >= 0 ? '&' : '?') +
'passage=' + encodeURIComponent(query) + '&bible=' + encodeURIComponent(tr.apiId);
} else {
var eachVerse = encodeURIComponent('<sup>[VerseNum]</sup>[VerseText]');
url = 'https://api.biblia.com/v1/bible/content/' + encodeURIComponent(tr.apiId) + '.html?passage=' +
encodeURIComponent(query) + '&culture=es-PR&eachVerse=' + eachVerse + '&key=' + encodeURIComponent(apiKey || DEFAULT_BIBLIA_KEY);
}
var ctrl = typeof AbortController !== 'undefined' ? new AbortController() : null;
var timer = ctrl ? setTimeout(function () { ctrl.abort(); }, 10000) : null;
try {
var res = await fetch(url, ctrl ? { signal: ctrl.signal } : undefined);
if (!res.ok) throw new Error('HTTP ' + res.status);
var rawText = await res.text();
if (!rawText || rawText.trim().length < 5) throw new Error('Respuesta vac\u00eda');
var cleanHtml = sanitizeBibleHtml(rawText);
setCachedBible(cacheKey, cleanHtml);
return cleanHtml;
} finally {
if (timer) clearTimeout(timer);
}
}
async function fetchPassageHtml(refStr, translationId, proxyUrl, apiKey) {
var queries = normalizeRefForApi(refStr);
if (!queries.length) throw new Error('Referencia inv\u00e1lida');
var results = await Promise.allSettled(queries.map(function (q) {
return fetchSingleBibleQuery(q, translationId, proxyUrl, apiKey);
}));
var parts = [];
var errors = [];
for (var i = 0; i < results.length; i++) {
if (results[i].status === 'fulfilled') {
parts.push(results[i].value);
} else {
errors.push(results[i].reason);
}
}
if (!parts.length) {
throw errors[0] || new Error('No se pudo cargar la lectura');
}
return parts.join('');
}
var verovioState = {
promise: null,
tk: null,
svgCache: {},
parsedScoreCache: {}
};
function getPianoPlayer() {
return window.ODPianoPlayer || window.LSBPianoPlayer || null;
}
function ensureVerovio() {
var shared = window.__LSB_VEROVIO_SHARED__ || (window.__LSB_VEROVIO_SHARED__ = { tk: null, promise: null });
if (verovioState.tk) return Promise.resolve(verovioState.tk);
if (shared.tk) { verovioState.tk = shared.tk; return Promise.resolve(shared.tk); }
if (shared.promise) {
return shared.promise.then(function (tk) { verovioState.tk = tk; return tk; });
}
if (verovioState.promise) return verovioState.promise;
verovioState.promise = shared.promise = new Promise(function (resolve, reject) {
var settled = false;
function tryReadyToolkit() {
try {
if (window.verovio && window.verovio.toolkit) {
var candidate = new window.verovio.toolkit();
if (typeof candidate.getVersion === 'function' && candidate.getVersion()) {
return candidate;
}
}
} catch (_) {}
return null;
}
function finishResolve(tk) {
if (settled) return;
settled = true;
verovioState.tk = tk;
shared.tk = tk;
resolve(tk);
}
function finishReject(err) {
if (settled) return;
settled = true;
verovioState.promise = null;
shared.promise = null;
reject(err);
}
function waitForRuntime() {
var readyTk = tryReadyToolkit();
if (readyTk) {
finishResolve(readyTk);
return;
}
var mod = window.verovio && window.verovio.module;
if (mod) {
var prevCb = mod.onRuntimeInitialized;
mod.onRuntimeInitialized = function () {
if (typeof prevCb === 'function') {
try { prevCb(); } catch (_) {}
}
var tkNow = tryReadyToolkit();
if (tkNow) finishResolve(tkNow);
else finishReject(new Error('Verovio WASM no respondi\u00f3'));
};
}
var attempts = 0;
var pollTimer = setInterval(function () {
if (settled) { clearInterval(pollTimer); return; }
var tkPoll = tryReadyToolkit();
if (tkPoll) {
clearInterval(pollTimer);
finishResolve(tkPoll);
return;
}
if (++attempts > 160) {
clearInterval(pollTimer);
finishReject(new Error('Tiempo de espera agotado al iniciar Verovio'));
}
}, 75);
}
var immediateTk = tryReadyToolkit();
if (immediateTk) {
finishResolve(immediateTk);
return;
}
var existing = document.querySelector('script[data-od-verovio="1"], script[data-hm-verovio="1"]');
if (existing) {
if (window.verovio) {
waitForRuntime();
} else {
existing.addEventListener('load', waitForRuntime);
existing.addEventListener('error', function () {
finishReject(new Error('No se pudo cargar Verovio'));
});
}
return;
}
var s = document.createElement('script');
s.src = VEROVIO_URL;
s.async = true;
s.setAttribute('data-od-verovio', '1');
s.onload = waitForRuntime;
s.onerror = function () {
finishReject(new Error('No se pudo cargar Verovio'));
};
document.head.appendChild(s);
});
return verovioState.promise;
}
function normalizeSlHarmAlterGlyphs(svgStr) {
return svgStr
.replace(/[\uEA66\u266F]/g, '<tspan style="font-size:42%">#</tspan>')
.replace(/[\uEA64\u266D]/g, '<tspan style="font-size:44%">b</tspan>')
.replace(/\uEA65/g, '');
}
function renderMusicXmlToSvg(tk, cacheKey, xmlStr, containerWidth) {
var widthBucket = Math.max(850, Math.min(1350, Math.round((containerWidth || 620) * 1.9 / 50) * 50));
var fullKey = cacheKey + '|' + widthBucket;
if (verovioState.svgCache[fullKey]) return verovioState.svgCache[fullKey];
var isTone = cacheKey.indexOf('modo-') === 0;
tk.setOptions({
pageWidth: widthBucket,
pageHeight: 4000,
scale: isTone ? 42 : 40,
pageMarginLeft: 0,
pageMarginRight: 0,
pageMarginTop: 8,
pageMarginBottom: 8,
adjustPageHeight: true,
breaks: 'auto',
header: 'none',
footer: 'none',
spacingLinear: isTone ? 0.30 : 0.38,
spacingNonLinear: 0.62,
lyricSize: 3.5,
lyricTopMinMargin: 1.5,
measureMinWidth: isTone ? 16 : 20
});
tk.loadData(xmlStr);
var pages = [];
var noteMidiById = {};
var n = tk.getPageCount();
var noteIdRe = /class="[^"]*\bnote\b[^"]*"[^>]*\bid="([^"]+)"|\bid="([^"]+)"[^>]*class="[^"]*\bnote\b/g;
for (var i = 1; i <= n; i++) {
var svgStr = tk.renderToSVG(i);
if (typeof tk.getMIDIValuesForElement === 'function') {
var m;
noteIdRe.lastIndex = 0;
while ((m = noteIdRe.exec(svgStr)) !== null) {
var noteId = m[1] || m[2];
if (noteId && !noteMidiById[noteId]) {
try {
var vals = tk.getMIDIValuesForElement(noteId);
if (vals && isFinite(vals.pitch)) noteMidiById[noteId] = vals;
} catch (_) {}
}
}
}
svgStr = normalizeSlHarmAlterGlyphs(svgStr
.replace(/\b(fill|stroke|color)=(["'])(?:#000000|#000|black|rgb\(\s*0\s*,\s*0\s*,\s*0\s*\))\2/gi, '$1="currentColor"')
.replace(/\b(fill|stroke|color)\s*:\s*(?:#000000|#000|black|rgb\(\s*0\s*,\s*0\s*,\s*0\s*\))/gi, '$1:currentColor'));
pages.push(svgStr);
}
var res = { svgHtml: pages.join(''), noteMidiById: noteMidiById };
verovioState.svgCache[fullKey] = res;
return res;
}
function renderAntiphonRibbonSvg(tk, cacheKey, xmlStr) {
var fullKey = 'ribbon|' + cacheKey;
if (verovioState.svgCache[fullKey]) return verovioState.svgCache[fullKey];
tk.setOptions({
pageWidth: 16000,
pageHeight: 2000,
scale: 40,
pageMarginLeft: 12,
pageMarginRight: 18,
pageMarginTop: 8,
pageMarginBottom: 8,
adjustPageWidth: true,
adjustPageHeight: true,
breaks: 'none',
header: 'none',
footer: 'none',
spacingLinear: 0.42,
spacingNonLinear: 0.65,
lyricSize: 3.6,
lyricTopMinMargin: 1.8,
measureMinWidth: 24
});
tk.loadData(xmlStr);
var pages = [];
var noteMidiById = {};
var n = tk.getPageCount();
var noteIdRe = /class="[^"]*\bnote\b[^"]*"[^>]*\bid="([^"]+)"|\bid="([^"]+)"[^>]*class="[^"]*\bnote\b/g;
for (var i = 1; i <= n; i++) {
var svgStr = tk.renderToSVG(i);
if (typeof tk.getMIDIValuesForElement === 'function') {
var m;
noteIdRe.lastIndex = 0;
while ((m = noteIdRe.exec(svgStr)) !== null) {
var noteId = m[1] || m[2];
if (noteId && !noteMidiById[noteId]) {
try {
var vals = tk.getMIDIValuesForElement(noteId);
if (vals && isFinite(vals.pitch)) noteMidiById[noteId] = vals;
} catch (_) {}
}
}
}
svgStr = normalizeSlHarmAlterGlyphs(svgStr
.replace(/\b(fill|stroke|color)=(["'])(?:#000000|#000|black|rgb\(\s*0\s*,\s*0\s*,\s*0\s*\))\2/gi, '$1="currentColor"')
.replace(/\b(fill|stroke|color)\s*:\s*(?:#000000|#000|black|rgb\(\s*0\s*,\s*0\s*,\s*0\s*\))/gi, '$1:currentColor'));
pages.push(svgStr);
}
var res = { svgHtml: pages.join(''), noteMidiById: noteMidiById };
verovioState.svgCache[fullKey] = res;
return res;
}
function loadPrefs() {
try {
var raw = localStorage.getItem(PREF_KEY);
return raw ? JSON.parse(raw) : {};
} catch (_) {
return {};
}
}
function savePrefs(prefs) {
try {
localStorage.setItem(PREF_KEY, JSON.stringify(prefs));
} catch (_) {}
}
async function initApp(root) {
if (!root || root.getAttribute('data-sl-init') === '1') return;
root.setAttribute('data-sl-init', '1');
var hostHm = document.getElementById('himnario-app');
var baseUrl = (root.getAttribute('data-base-url') || (hostHm && hostHm.getAttribute('data-base-url')) || '').replace(/\/+$/, '');
var proxyUrl = (root.getAttribute('data-biblia-proxy') || '').trim();
var apiKey = (root.getAttribute('data-biblia-key') || DEFAULT_BIBLIA_KEY).trim();
var DEFAULT_FONT_SCALE = 1.2;
var FONT_SCALE_VER = 3;
var saved = loadPrefs();
var initTr = TRANSLATIONS[saved.translation] ? saved.translation : 'RVR60';
var initFontScale = (saved.fontScaleVer === FONT_SCALE_VER && Number(saved.fontScale) >= 0.8 && Number(saved.fontScale) <= 2.0)
? Number(saved.fontScale)
: DEFAULT_FONT_SCALE;
var initSurface = (saved.surface === 'paper' || saved.surface === 'night') ? saved.surface : 'light';
var bootNow = new Date();
var urlInitDate = bootNow;
var urlInitOffice = getOfficeForHour(bootNow.getHours());
var urlInitPsalm = '';
var urlInitTone = null;
try {
if (typeof window !== 'undefined' && window.location && window.location.search) {
var usp = new URLSearchParams(window.location.search);
var qDate = usp.get('date');
if (qDate && /^\d{4}-\d{2}-\d{2}$/.test(qDate)) {
urlInitDate = parseISODateLocal(qDate);
}
var qOff = usp.get('office');
if (qOff === 'morning' || qOff === 'midday' || qOff === 'evening' || qOff === 'night') {
urlInitOffice = qOff;
}
var qPsalm = (usp.get('psalm') || '').trim();
if (qPsalm) urlInitPsalm = qPsalm;
var qTone = (usp.get('tone') || '').trim();
if (qTone && MODE_LABELS[qTone]) urlInitTone = qTone;
var qSurf = (usp.get('surface') || '').trim();
if (qSurf === 'light' || qSurf === 'paper' || qSurf === 'night') initSurface = qSurf;
}
} catch (_) {}
var state = {
date: urlInitDate,
office: urlInitOffice,
fontScale: initFontScale,
translation: initTr,
surface: initSurface,
instrumentMode: saved.instrumentMode !== false,
chantTipSeen: Boolean(saved.chantTipSeen),
chantInputMode: saved.chantInputMode === 'tap' ? 'tap' : 'hold',
chantTempo: CHANT_TEMPOS[saved.chantTempo] ? saved.chantTempo : 'normal',
chantChords: saved.chantChords !== false,
showPointing: saved.showPointing !== false,
showMusic: saved.showMusic !== false,
showAntiphon: saved.showAntiphon !== false,
selectedModeOverride: urlInitTone,
psalmOpen: true,
selectedPsalmSlug: null,
vespersPick: 0,
forceFullChapter: false,
pickerOpen: false,
pickerTab: 'all',
pickerModeFilter: '',
pickerQuery: '',
pickerView: saved.pickerView === 'list' ? 'list' : 'grid',
favoritePsalms: Array.isArray(saved.favoritePsalms) ? saved.favoritePsalms : [],
calendar: null,
psalterIndex: null,
psalterDocs: {},
tonesXml: null,
antiphonsXml: null
};
var PSALTER_DAVID_URI = '';
var chantState = {
stepIdx: 0,
phase: 'idle', 
steps: [],
modeKey: null,
antKey: null,
antText: '',
antParsed: null,
toneMeasures: null,
toneSvgHtml: '',
toneSvgModeKey: null,
toneScoreDomId: null,
antScoreDomId: null,
tipOpen: false,
optsOpen: false,
dockMinimized: false,
psalmInView: true,
activePointerId: null,
spaceHeld: false,
bellowsAir: 1,
bellowsRaf: null,
bellowsStartTs: 0,
bellowsStartAir: 1,
bellowsDurMs: 1100,
antProgRaf: null,
antStartTs: 0,
antDurMs: 0,
antBallRaf: null,
antBallStartPerf: 0,
antBallTiming: null,
antBallActiveSyl: -1,
antHolding: false,
antCursorBeat: 0,
antNextNotePtr: 0,
antNextHarmPtr: 0,
antLastTickTime: 0,
antTickInterval: null,
antCueTimer: null,
antPendingHarmTimers: [],
inlineAntBallRig: null,
dockAntBallRig: null,
dockAntKeyRendered: null,
lastPtrHandledTs: 0
};
root.removeAttribute('data-theme');
function applySurfaceAndScale() {
if (state.surface === 'paper' || state.surface === 'night') {
root.setAttribute('data-od-surface', state.surface);
} else {
root.removeAttribute('data-od-surface');
}
root.classList.toggle('is-inst-mode', Boolean(state.instrumentMode));
root.style.setProperty('--od-font-scale', String(state.fontScale));
}
applySurfaceAndScale();
root.innerHTML =
'<section class="od-psalm-card is-open" data-od="psalm-section" aria-label="Salterio"></section>' +
'<footer class="od-footer-meta">Salterio puntuado \u00b7 <i>Cantata</i> \u00b7 Tabla de Salmos diarios (p. 340)</footer>' +
'<div class="od-chant-dock" data-od="chant-dock" aria-live="polite"></div>' +
'<div class="sl-picker-layer" data-od="picker-layer" hidden></div>' +
'<div class="od-toast" data-od="toast" role="status" aria-live="polite" hidden></div>' +
'<div class="od-sr-only" data-od="live-announcer" aria-live="polite"></div>';
var els = {
psalmSection:  root.querySelector('[data-od="psalm-section"]'),
chantDock:     root.querySelector('[data-od="chant-dock"]'),
pickerLayer:   root.querySelector('[data-od="picker-layer"]'),
toast:         root.querySelector('[data-od="toast"]'),
liveAnnouncer: root.querySelector('[data-od="live-announcer"]')
};
var toastTimer = null;
function showToast(msg) {
if (!els.toast) return;
els.toast.textContent = msg;
els.toast.hidden = false;
clearTimeout(toastTimer);
toastTimer = setTimeout(function () {
if (els.toast) els.toast.hidden = true;
}, 2600);
}
function announceLive(msg) {
if (els.liveAnnouncer) els.liveAnnouncer.textContent = msg || '';
}
function persistPrefs() {
savePrefs({
fontScale: state.fontScale,
fontScaleVer: FONT_SCALE_VER,
translation: state.translation,
surface: state.surface,
instrumentMode: state.instrumentMode,
chantTipSeen: state.chantTipSeen,
chantInputMode: state.chantInputMode,
chantTempo: state.chantTempo,
chantChords: state.chantChords,
showPointing: state.showPointing,
showMusic: state.showMusic,
showAntiphon: state.showAntiphon,
favoritePsalms: state.favoritePsalms,
pickerView: state.pickerView
});
}
var wakeLockSentinel = null;
async function syncWakeLock() {
try {
if (typeof navigator === 'undefined' || !navigator.wakeLock || typeof navigator.wakeLock.request !== 'function') return;
var shouldLock = Boolean(state.instrumentMode && state.psalmOpen && chantState.psalmInView);
if (shouldLock && !wakeLockSentinel) {
wakeLockSentinel = await navigator.wakeLock.request('screen').catch(function () { return null; });
if (wakeLockSentinel && typeof wakeLockSentinel.addEventListener === 'function') {
wakeLockSentinel.addEventListener('release', function () { wakeLockSentinel = null; });
}
} else if (!shouldLock && wakeLockSentinel) {
var s = wakeLockSentinel;
wakeLockSentinel = null;
s.release().catch(function () {});
}
} catch (_) {}
}
async function loadAllData() {
var inline = window.__SL_INLINE_DATA__;
if (inline) {
var res = await Promise.all([
inline.calendar ? Promise.resolve(inline.calendar) : decodeGzipBase64Json(inline.calendarGz).catch(function () { return null; }),
inline.psalterGz ? decodeGzipBase64Json(inline.psalterGz).catch(function () { return null; }) : Promise.resolve(null),
inline.musicGz ? decodeGzipBase64Json(inline.musicGz).catch(function () { return null; }) : Promise.resolve(null)
]);
state.calendar = res[0];
if (res[1]) {
state.psalterDocs = res[1];
state.psalterIndex = {};
Object.keys(res[1]).forEach(function (slug) {
var d = res[1][slug];
var tuple = getPsalmSortTuple(slug);
var item = {
t: d.t,
m: d.m,
a: !!d.a,
n: tuple[0],
v: tuple[1],
inc: extractPsalmIncipit(d)
};
if (d.a) item.at = d.a;
state.psalterIndex[slug] = item;
});
}
if (res[2]) {
state.tonesXml = res[2].tones || {};
state.antiphonsXml = res[2].antiphons || {};
}
return;
}
var prefix = baseUrl ? baseUrl + '/' : '';
var responses = await Promise.all([
fetch(prefix + 'data/daily-psalms.json').then(function (r) { return r.json(); }),
fetch(prefix + 'data/psalms-index.json').then(function (r) { return r.json(); })
]);
state.calendar = { psalms: responses[0] };
state.psalterIndex = responses[1];
}
async function getPsalmDoc(slug) {
if (!slug) return null;
if (state.psalterDocs[slug]) return state.psalterDocs[slug];
var prefix = baseUrl ? baseUrl + '/' : '';
var doc = await fetch(prefix + 'data/psalms/' + encodeURIComponent(slug) + '.json').then(function (r) {
if (!r.ok) throw new Error('HTTP ' + r.status);
return r.json();
});
state.psalterDocs[slug] = doc;
return doc;
}
async function getMusicAssets() {
if (state.tonesXml && state.antiphonsXml) {
return { tones: state.tonesXml, antiphons: state.antiphonsXml };
}
var prefix = baseUrl ? baseUrl + '/' : '';
var res = await Promise.all([
fetch(prefix + 'data/music/tones.json').then(function (r) { return r.json(); }),
fetch(prefix + 'data/music/antiphons.json').then(function (r) { return r.json(); })
]);
state.tonesXml = res[0];
state.antiphonsXml = res[1];
return { tones: state.tonesXml, antiphons: state.antiphonsXml };
}
function bindScoreClicks(containerEl, parsed, noteMidiById) {
var player = getPianoPlayer();
if (!player) return { noteEls: [], harmEls: [] };
var noteEls = Array.prototype.slice.call(containerEl.querySelectorAll('svg g.note'));
var harmEls = Array.prototype.slice.call(containerEl.querySelectorAll('svg g.harm'));
containerEl._slScoreData = { parsed: parsed, noteMidiById: noteMidiById, noteEls: noteEls, harmEls: harmEls };
if (!containerEl._slScoreDelegated) {
containerEl._slScoreDelegated = true;
containerEl.addEventListener('click', function (e) {
var sd = containerEl._slScoreData;
if (!sd) return;
var t = (e.target && e.target.nodeType === 3) ? e.target.parentElement : e.target;
if (t && !t.closest && t.correspondingUseElement) t = t.correspondingUseElement;
var nEl = t && t.closest ? t.closest('g.note') : null;
if (nEl) {
e.stopPropagation();
if (typeof player.unlockAudio === 'function') player.unlockAudio();
var nIdx = sd.noteEls.indexOf(nEl);
var attrMidi = nEl.getAttribute ? nEl.getAttribute('data-midi') : null;
var fromVerovio = nEl.id && sd.noteMidiById ? sd.noteMidiById[nEl.id] : null;
var fromXml = (nIdx >= 0 && sd.parsed && sd.parsed.notes) ? sd.parsed.notes[nIdx] : null;
var midi = (attrMidi != null && attrMidi !== '' && isFinite(Number(attrMidi))) ? Number(attrMidi)
: ((fromVerovio && isFinite(fromVerovio.pitch)) ? fromVerovio.pitch : (fromXml ? fromXml.midi : null));
if (midi != null) {
player.playNote(midi, 0.78, 0.85);
nEl.classList.add('od-note-playing', 'is-playing');
clearTimeout(nEl._odFlashTimer);
nEl._odFlashTimer = setTimeout(function () {
nEl.classList.remove('od-note-playing', 'is-playing');
}, 460);
}
return;
}
var hEl = t && t.closest ? t.closest('g.harm') : null;
if (hEl) {
e.stopPropagation();
if (typeof player.unlockAudio === 'function') player.unlockAudio();
var hIdx = sd.harmEls.indexOf(hEl);
var harm = (hIdx >= 0 && sd.parsed && sd.parsed.harmonies) ? sd.parsed.harmonies[hIdx] : null;
if (harm && harm.midiNotes && harm.midiNotes.length) {
player.playChord(harm.midiNotes, 1.45, 0.64, 24);
hEl.classList.add('od-harm-playing');
clearTimeout(hEl._odFlashTimer);
hEl._odFlashTimer = setTimeout(function () { hEl.classList.remove('od-harm-playing'); }, 900);
}
}
});
}
return { noteEls: noteEls, harmEls: harmEls };
}
function bindInteractiveScore(containerEl, xml, cacheKey, noteMidiById, opts) {
var player = getPianoPlayer();
if (!player) return;
var parsed = verovioState.parsedScoreCache[cacheKey];
if (!parsed) {
parsed = player.parseMusicXmlScore(xml);
verovioState.parsedScoreCache[cacheKey] = parsed;
}
var bound = bindScoreClicks(containerEl, parsed, noteMidiById);
var noteEls = bound.noteEls;
var harmEls = bound.harmEls;
var isAntiphon = Boolean(opts && opts.isAntiphon);
var playBtn = containerEl.querySelector('.od-mp-play');
var chordsChk = containerEl.querySelector('.od-mp-chords-chk');
function clearAllHighlights() {
var playingBtns = root.querySelectorAll('.od-mp-play.is-playing');
for (var b = 0; b < playingBtns.length; b++) {
playingBtns[b].classList.remove('is-playing');
playingBtns[b].textContent = '\u25b6 Escuchar';
}
var activeNotes = root.querySelectorAll('.od-note-playing');
for (var ni = 0; ni < activeNotes.length; ni++) activeNotes[ni].classList.remove('od-note-playing');
var activeHarms = root.querySelectorAll('.od-harm-playing');
for (var hi = 0; hi < activeHarms.length; hi++) activeHarms[hi].classList.remove('od-harm-playing');
}
if (playBtn && parsed && parsed.notes && parsed.notes.length) {
playBtn.addEventListener('click', function () {
if (typeof player.unlockAudio === 'function') player.unlockAudio();
if (playBtn.classList.contains('is-playing')) {
player.stopScore();
return;
}
player.stopScore();
if (isAntiphon) {
stopAntiphonHold(true);
resetAntiphonCursor();
}
clearAllHighlights();
playBtn.classList.add('is-playing');
playBtn.textContent = '\u25a0 Detener';
var antFactor = isAntiphon ? (state.chantTempo === 'slow' ? 0.88 : (state.chantTempo === 'brisk' ? 1.12 : 1)) : 1;
player.playScore(parsed, {
includeChords: chordsChk ? chordsChk.checked : true,
tempoFactor: antFactor,
onStart: function (totalMs, timingInfo) {
if (isAntiphon && timingInfo) {
startAntiphonBallLoop(parsed, timingInfo);
}
},
onNoteStart: function (idx) {
if (!isAntiphon && noteEls[idx]) noteEls[idx].classList.add('od-note-playing');
},
onNoteEnd: function (idx) {
if (!isAntiphon && noteEls[idx]) noteEls[idx].classList.remove('od-note-playing');
},
onHarmStart: function (idx) {
if (harmEls[idx]) harmEls[idx].classList.add('od-harm-playing');
},
onHarmEnd: function (idx) {
if (harmEls[idx]) harmEls[idx].classList.remove('od-harm-playing');
},
onStop: function () {
if (isAntiphon) stopAntiphonBallLoop(true);
clearAllHighlights();
}
});
});
}
}
var scoreRenderToken = 0;
async function mountScores(slots) {
var player = getPianoPlayer();
if (player) player.stopScore();
stopAntiphonBallLoop(false);
chantState.inlineAntBallRig = null;
if (!slots.length || !state.showMusic) return;
var myToken = ++scoreRenderToken;
try {
var barHtml = player ? (
'<div class="od-music-player-bar">' +
'<button type="button" class="od-mp-btn od-mp-play">\u25b6 Escuchar</button>' +
'<label class="od-mp-chords-lbl" title="Incluir acompa\u00f1amiento de acordes">' +
'<input type="checkbox" class="od-mp-chords-chk" checked>' +
'<span>Acordes</span>' +
'</label>' +
'<span class="od-mp-hint">Toca cualquier nota o acorde</span>' +
'</div>'
) : '';
var results = await Promise.all([
ensureVerovio(),
getMusicAssets()
]);
if (myToken !== scoreRenderToken) return;
var tk = results[0];
var assets = results[1];
for (var i = 0; i < slots.length; i++) {
var slot = slots[i];
var el = document.getElementById(slot.domId);
if (!el) continue;
var xml = slot.kind === 'tone' ? assets.tones[slot.key] : assets.antiphons[slot.key];
if (!xml) {
el.innerHTML = '';
continue;
}
var rendered = renderMusicXmlToSvg(tk, slot.key, xml, el.clientWidth || 620);
var svgOut = rendered.svgHtml;
var midiMap = rendered.noteMidiById;
if (slot.kind === 'tone' && slot.key === chantState.modeKey) {
chantState.toneSvgHtml = svgOut;
chantState.toneSvgModeKey = slot.key;
}
el.innerHTML = barHtml + '<div class="od-score-svg">' + svgOut + '</div>';
var antRig = null;
if (slot.kind === 'antiphon' && player) {
var antParsed = verovioState.parsedScoreCache[slot.key];
if (!antParsed) {
antParsed = player.parseMusicXmlScore(xml);
verovioState.parsedScoreCache[slot.key] = antParsed;
}
var svgWrap = el.querySelector('.od-score-svg');
if (svgWrap && antParsed && antParsed.notes && antParsed.notes.length) {
antRig = enhanceAntiphonScoreWithBall(svgWrap, antParsed, 'inline', false);
chantState.inlineAntBallRig = antRig;
}
}
if (player) {
bindInteractiveScore(el, xml, slot.key, midiMap, {
isAntiphon: slot.kind === 'antiphon',
rig: antRig
});
}
}
} catch (_) {
if (myToken !== scoreRenderToken) return;
for (var j = 0; j < slots.length; j++) {
var elErr = document.getElementById(slots[j].domId);
if (elErr && elErr.innerHTML.indexOf('<svg') === -1) {
elErr.innerHTML = '<div class="od-score-loading">Partitura no disponible sin conexi\u00f3n.</div>';
}
}
}
}
function getToneScoreHosts(domId) {
var hosts = [];
if (domId && domId !== 'dock-tone') {
var el = document.getElementById(domId);
if (el) hosts.push(el);
} else if (!domId) {
hosts.push(root);
}
return hosts;
}
function clearScoreHighlights(domId) {
var hosts = getToneScoreHosts(domId);
for (var h = 0; h < hosts.length; h++) {
var ns = hosts[h].querySelectorAll('.od-note-playing');
for (var i = 0; i < ns.length; i++) ns[i].classList.remove('od-note-playing');
var hs = hosts[h].querySelectorAll('.od-harm-playing');
for (var j = 0; j < hs.length; j++) hs[j].classList.remove('od-harm-playing');
}
}
function setScoreHighlight(domId, kind, idx, active) {
if (idx == null || idx < 0 || !domId) return;
var hosts = getToneScoreHosts(domId);
var sel = kind === 'note' ? 'svg g.note' : 'svg g.harm';
var cls = kind === 'note' ? 'od-note-playing' : 'od-harm-playing';
for (var h = 0; h < hosts.length; h++) {
var list = hosts[h].querySelectorAll(sel);
if (list[idx]) list[idx].classList.toggle(cls, Boolean(active));
}
}
function scrollLineIntoComfortZone(lineEl, forceScroll) {
if (!lineEl || typeof lineEl.getBoundingClientRect !== 'function' || typeof window === 'undefined') return;
var rect = lineEl.getBoundingClientRect();
if (rect.width === 0 && rect.height === 0) return;
var vh = window.innerHeight || 800;
var isMob = (window.innerWidth || 1024) <= 680;
var dockVis = Boolean(els.chantDock && els.chantDock.classList.contains('is-visible'));
var dockH = dockVis ? (chantState.dockMinimized ? Math.max(44, els.chantDock.offsetHeight || 48) : Math.max(isMob ? 170 : 190, els.chantDock.offsetHeight || (isMob ? 210 : 230))) : 0;
var topSafe = isMob ? 64 : 84;
var bottomSafe = Math.max(topSafe + 72, vh - dockH - 14);
var visibleBand = Math.max(72, bottomSafe - topSafe);
var anchorY = topSafe + Math.min(isMob ? 34 : 76, Math.round(visibleBand * 0.22));
if (forceScroll || rect.top < topSafe + 4 || rect.bottom > bottomSafe) {
var curY = window.scrollY != null ? window.scrollY : (window.pageYOffset || 0);
var targetY = Math.max(0, Math.round(curY + rect.top - anchorY));
if (Math.abs(targetY - curY) >= 12) {
try {
window.scrollTo({ top: targetY, behavior: 'smooth' });
} catch (_) {
window.scrollTo(0, targetY);
}
}
}
}
function updateHalfLineVisuals() {
var lines = els.psalmSection.querySelectorAll('[data-od-step]');
for (var i = 0; i < lines.length; i++) {
lines[i].classList.remove('is-step-ready', 'is-holding', 'is-releasing', 'is-antiphon-playing');
}
var phraseBar = els.chantDock ? els.chantDock.querySelector('[data-od="dock-phrase"]') : null;
if (phraseBar) {
phraseBar.classList.remove('is-holding', 'is-releasing', 'is-antiphon-playing');
}
if (!state.instrumentMode || !chantState.steps.length) return;
var activeEl = els.psalmSection.querySelector('[data-od-step="' + chantState.stepIdx + '"]');
if (activeEl) {
if (chantState.phase === 'holding') activeEl.classList.add('is-holding');
else if (chantState.phase === 'releasing') activeEl.classList.add('is-releasing');
else if (chantState.phase === 'antiphon-playing') activeEl.classList.add('is-antiphon-playing');
else if (chantState.phase === 'idle') activeEl.classList.add('is-step-ready');
}
if (phraseBar) {
if (chantState.phase === 'holding') phraseBar.classList.add('is-holding');
else if (chantState.phase === 'releasing') phraseBar.classList.add('is-releasing');
else if (chantState.phase === 'antiphon-playing') phraseBar.classList.add('is-antiphon-playing');
}
}
var BELLOWS_CIRCUM = 282.74;
var DIAMOND_PERIM = 248.90;
function isAntiphonLocked() {
return Boolean(chantState.antHolding);
}
function stopAntiphonProgress() {
if (chantState.antProgRaf != null && typeof cancelAnimationFrame === 'function') {
cancelAnimationFrame(chantState.antProgRaf);
}
chantState.antProgRaf = null;
}
function startAntiphonProgress(durationMs) {
stopAntiphonProgress();
var dur = Math.max(400, Number(durationMs) || 3000);
chantState.antDurMs = dur;
var nowFn = (typeof performance !== 'undefined' && performance.now) ? function () { return performance.now(); } : function () { return Date.now(); };
chantState.antStartTs = nowFn();
function updateBar(frac) {
var progEl = els.chantDock ? els.chantDock.querySelector('.od-orb-diamond-prog') : null;
if (progEl) {
progEl.style.strokeDashoffset = (DIAMOND_PERIM * Math.max(0, Math.min(1, frac))).toFixed(2);
}
}
updateBar(0);
if (prefersReducedMotion() || typeof requestAnimationFrame !== 'function') return;
function tick() {
if (chantState.phase !== 'antiphon-playing') {
chantState.antProgRaf = null;
return;
}
var elapsed = Math.max(0, nowFn() - chantState.antStartTs);
var t = Math.min(1, elapsed / chantState.antDurMs);
updateBar(t);
if (t < 1) {
chantState.antProgRaf = requestAnimationFrame(tick);
} else {
chantState.antProgRaf = null;
}
}
chantState.antProgRaf = requestAnimationFrame(tick);
}
function prefersReducedMotion() {
try {
return Boolean(typeof window !== 'undefined' && window.matchMedia && window.matchMedia('(prefers-reduced-motion: reduce)').matches);
} catch (_) {
return false;
}
}
var CHANT_HAPTICS = {
pressIn: 14, 
popOut: 9    
};
function triggerChantHaptic(pattern) {
try {
if (typeof navigator !== 'undefined' && typeof navigator.vibrate === 'function') {
navigator.vibrate(pattern);
}
} catch (_) {}
}
function stopBellowsAnim() {
if (chantState.bellowsRaf != null && typeof cancelAnimationFrame === 'function') {
cancelAnimationFrame(chantState.bellowsRaf);
}
chantState.bellowsRaf = null;
}
function applyBellowsVisuals(air, extraScale) {
var clamped = Math.max(0.14, Math.min(1, Number(air) || 1));
var holdBtn = els.chantDock ? els.chantDock.querySelector('[data-od-chant="hold-btn"]') : null;
if (!holdBtn) return;
var scaleMul = extraScale || 1;
var orbScale = (0.76 + 0.24 * clamped) * scaleMul;
var pleatScale = 0.58 + 0.42 * clamped;
holdBtn.style.setProperty('--orb-air', clamped.toFixed(4));
holdBtn.style.setProperty('--orb-scale', orbScale.toFixed(4));
holdBtn.style.setProperty('--pleat-scale', pleatScale.toFixed(4));
var arc = holdBtn.querySelector('.od-orb-air-arc');
if (arc) {
arc.style.strokeDashoffset = (BELLOWS_CIRCUM * (1 - clamped)).toFixed(2);
}
}
function startBellowsExhale() {
stopBellowsAnim();
if (prefersReducedMotion() || typeof requestAnimationFrame !== 'function') {
chantState.bellowsAir = 0.28;
applyBellowsVisuals(0.28, 1);
return;
}
var nowFn = (typeof performance !== 'undefined' && performance.now) ? function () { return performance.now(); } : function () { return Date.now(); };
chantState.bellowsStartTs = nowFn();
chantState.bellowsStartAir = Math.max(0.25, chantState.bellowsAir || 1);
function tick() {
if (chantState.phase !== 'holding') {
chantState.bellowsRaf = null;
return;
}
var elapsed = Math.max(0, nowFn() - chantState.bellowsStartTs);
var air = 0.16 + (chantState.bellowsStartAir - 0.16) * Math.exp(-elapsed / 4200);
chantState.bellowsAir = air;
applyBellowsVisuals(air, 1);
chantState.bellowsRaf = requestAnimationFrame(tick);
}
chantState.bellowsRaf = requestAnimationFrame(tick);
}
function startBellowsInhale(durationMs) {
stopBellowsAnim();
if (prefersReducedMotion() || typeof requestAnimationFrame !== 'function') {
chantState.bellowsAir = 1;
applyBellowsVisuals(1, 1);
return;
}
var nowFn = (typeof performance !== 'undefined' && performance.now) ? function () { return performance.now(); } : function () { return Date.now(); };
chantState.bellowsStartTs = nowFn();
chantState.bellowsStartAir = Math.max(0.14, Math.min(0.96, chantState.bellowsAir || 0.25));
chantState.bellowsDurMs = Math.max(420, Math.round((durationMs || 1050) * 0.92));
function tick() {
if (chantState.phase !== 'releasing') {
chantState.bellowsRaf = null;
return;
}
var elapsed = Math.max(0, nowFn() - chantState.bellowsStartTs);
var t = Math.min(1, elapsed / chantState.bellowsDurMs);
var eased = 1 - Math.pow(1 - t, 3);
var air = chantState.bellowsStartAir + (1 - chantState.bellowsStartAir) * eased;
var swell = 1 + 0.055 * Math.sin(t * Math.PI);
chantState.bellowsAir = air;
applyBellowsVisuals(air, swell);
if (t < 1) {
chantState.bellowsRaf = requestAnimationFrame(tick);
} else {
chantState.bellowsAir = 1;
chantState.bellowsRaf = null;
applyBellowsVisuals(1, 1);
}
}
chantState.bellowsRaf = requestAnimationFrame(tick);
}
function pulseOrbNote() {
var holdBtn = els.chantDock ? els.chantDock.querySelector('[data-od-chant="hold-btn"]') : null;
if (!holdBtn) return;
holdBtn.classList.remove('is-note-pulse');
void holdBtn.offsetWidth;
holdBtn.classList.add('is-note-pulse');
}
function getOrbAriaLabel(isDone, isAntStep) {
if (isDone) return 'Repetir Salmo desde el inicio';
if (isAntStep) {
if (chantState.antHolding) {
return state.chantInputMode === 'tap'
? 'Cantando ant\u00edfona; tocar para pausar'
: 'Cantando ant\u00edfona; soltar para pausar';
}
return state.chantInputMode === 'tap'
? 'Tocar para cantar la ant\u00edfona (o barra espaciadora)'
: 'Mantener presionado para cantar la ant\u00edfona (o barra espaciadora)';
}
if (chantState.phase === 'holding') {
return state.chantInputMode === 'tap'
? 'Recitando; tocar para escuchar la cadencia'
: 'Recitando; soltar para escuchar la cadencia';
}
if (chantState.phase === 'releasing') return 'Resolviendo cadencia';
return state.chantInputMode === 'tap'
? 'Tocar para recitar (o barra espaciadora)'
: 'Mantener para recitar y soltar en la cadencia';
}
var DIATONIC_IDX = { C: 0, D: 1, E: 2, F: 3, G: 4, A: 5, B: 6 };
var SVG_NS = 'http://www.w3.org/2000/svg';
function noteDiatonicPos(step, octave, midi) {
var s = step ? DIATONIC_IDX[String(step).toUpperCase()] : null;
if (s != null && Number.isFinite(Number(octave))) return Number(octave) * 7 + s;
return Math.round((Number(midi || 69) - 12) * (7 / 12));
}
var TREBLE_CLEF_PATH_D = 'M441 -245c-23 -4 -48 -6 -76 -6c-59 0 -102 7 -130 20c-88 42 -150 93 -187 154c-26 44 -43 103 -48 176c0 6 -1 13 -1 19c0 54 15 111 45 170c29 57 65 106 110 148s96 85 153 127c-3 16 -8 46 -13 92c-4 43 -5 73 -5 89c0 117 16 172 69 257c34 54 64 82 89 82 c21 0 43 -30 69 -92s39 -115 41 -159v-15c0 -109 -21 -162 -67 -241c-13 -20 -63 -90 -98 -118c-13 -9 -25 -19 -37 -29l31 -181c8 1 18 2 28 2c58 0 102 -12 133 -35c59 -43 92 -104 98 -184c1 -7 1 -15 1 -22c0 -123 -87 -209 -181 -248c8 -57 17 -110 25 -162 c5 -31 6 -58 6 -80c0 -30 -5 -53 -14 -70c-35 -64 -88 -99 -158 -103c-5 0 -11 -1 -16 -1c-37 0 -72 10 -108 27c-50 24 -77 59 -80 105v11c0 29 7 55 20 76c18 28 45 42 79 44h6c49 0 93 -42 97 -87v-9c0 -51 -34 -86 -105 -106c17 -24 51 -36 102 -36c62 0 116 43 140 85 c9 16 13 41 13 74c0 20 -1 42 -5 67c-8 53 -18 106 -26 159zM461 939c-95 0 -135 -175 -135 -286c0 -24 2 -48 5 -71c50 39 92 82 127 128c40 53 60 100 60 140v8c-4 53 -22 81 -55 81h-2zM406 119l54 -326c73 25 110 78 110 161c0 7 0 15 -1 23c-7 95 -57 142 -151 142h-12 zM382 117c-72 -2 -128 -47 -128 -120v-7c2 -46 43 -99 75 -115c-3 -2 -7 -5 -10 -10c-70 33 -116 88 -123 172v11c0 68 44 126 88 159c23 17 49 29 78 36l-29 170c-21 -13 -52 -37 -92 -73c-50 -44 -86 -84 -109 -119c-45 -69 -67 -130 -67 -182v-13c5 -68 35 -127 93 -176 s125 -73 203 -73c25 0 50 3 75 9c-19 111 -36 221 -54 331z';
var TREBLE_CLEF_SVG =
'<svg class="od-staff-clef" viewBox="0 0 28 62" aria-hidden="true">' +
'<path d="' + TREBLE_CLEF_PATH_D + '" fill="currentColor" transform="translate(5.5, 30) scale(0.024, -0.024)"/>' +
'</svg>';
function notePitchToY(step, octave, midi) {
var dp = noteDiatonicPos(step, octave, midi);
var y = 24 - (dp - 34) * 3;
return Math.max(6, Math.min(54, y));
}
function getLedgerYs(dp) {
var ys = [];
if (dp <= 28) {
for (var ld = 28; ld >= dp; ld -= 2) ys.push(24 - (ld - 34) * 3);
} else if (dp >= 40) {
for (var lu = 40; lu <= dp; lu += 2) ys.push(24 - (lu - 34) * 3);
}
return ys;
}
function buildNeumePath(cx, cy, hw, hh) {
var tilt = 0.65;
var bow = hh * 0.28;
var xL = (cx - hw).toFixed(1), xR = (cx + hw).toFixed(1);
var yTL = (cy - hh + tilt).toFixed(1), yTR = (cy - hh - tilt).toFixed(1);
var yBR = (cy + hh - tilt).toFixed(1), yBL = (cy + hh + tilt).toFixed(1);
var yTC = (cy - hh + bow).toFixed(1), yBC = (cy + hh - bow).toFixed(1);
var xC = cx.toFixed(1);
return 'M ' + xL + ' ' + yTL +
' Q ' + xC + ' ' + yTC + ', ' + xR + ' ' + yTR +
' L ' + xR + ' ' + yBR +
' Q ' + xC + ' ' + yBC + ', ' + xL + ' ' + yBL + ' Z';
}
function buildPsalterCornersMarkup() {
var corners = ['is-tl', 'is-tr', 'is-bl', 'is-br'];
var body =
'<path d="M2 22 V6 C2 3.8 3.8 2 6 2 H22" fill="none" stroke="currentColor" stroke-width="1.4" stroke-linecap="round"/>' +
'<path d="M5.5 16.5 V8.5 C5.5 6.8 6.8 5.5 8.5 5.5 H16.5" fill="none" stroke="currentColor" stroke-width="0.9" opacity="0.7" stroke-linecap="round"/>' +
'<path d="M6 6 C8 6 10 8 9 10 C7.5 9.5 6 8 6 6 Z" class="od-psalter-corner-leaf"/>' +
'<circle cx="11.5" cy="5.5" r="1.15" fill="currentColor"/>' +
'<circle cx="5.5" cy="11.5" r="1.15" fill="currentColor"/>';
return corners.map(function (cls) {
return '<svg class="od-psalter-corner ' + cls + '" viewBox="0 0 24 24" aria-hidden="true">' + body + '</svg>';
}).join('');
}
function buildNoteStageMarkup() {
return '<div class="od-chant-note-stage" data-od="dock-note-stage" aria-hidden="true">' +
'<div class="od-staff-lines">' +
'<span style="top:12px"></span><span style="top:18px"></span><span style="top:24px"></span><span style="top:30px"></span><span style="top:36px"></span>' +
'</div>' +
TREBLE_CLEF_SVG +
'<svg class="od-note-ribbon-svg" viewBox="0 0 300 62" preserveAspectRatio="xMidYMid meet">' +
'<g class="od-note-ghost-layer" data-od="note-ghost"></g>' +
'<g class="od-note-live-layer" data-od="note-live"></g>' +
'</svg>' +
'</div>';
}
function updateGhostCueNote() {
if (!els.chantDock) return;
var layer = els.chantDock.querySelector('[data-od="note-ghost"]');
if (layer) layer.innerHTML = '';
}
function removeSvgElAfterFade(el) {
el.classList.remove('is-sounding');
el.classList.add('is-fading');
setTimeout(function () {
if (el && el.parentNode) el.parentNode.removeChild(el);
}, 540);
}
function fadeLiveChantNote(noteIndex, isHoldOnly) {
if (!els.chantDock) return;
var layer = els.chantDock.querySelector('[data-od="note-live"]');
if (!layer) return;
var items = layer.querySelectorAll('.od-live-note');
for (var i = 0; i < items.length; i++) {
var it = items[i];
if (isHoldOnly && !it.classList.contains('is-hold')) continue;
if (!isHoldOnly && noteIndex != null && it.getAttribute('data-note-id') !== String(noteIndex)) continue;
if (!it.classList.contains('is-fading')) removeSvgElAfterFade(it);
}
}
function clearLiveChantNotes(immediate) {
if (!els.chantDock) return;
var layer = els.chantDock.querySelector('[data-od="note-live"]');
if (!layer) return;
if (immediate) {
layer.innerHTML = '';
return;
}
var items = layer.querySelectorAll('.od-live-note');
for (var i = 0; i < items.length; i++) {
if (!items[i].classList.contains('is-fading')) removeSvgElAfterFade(items[i]);
}
}
function showLiveChantNote(noteIndex, noteInfo) {
if (!els.chantDock || !noteInfo) return;
var layer = els.chantDock.querySelector('[data-od="note-live"]');
if (!layer || typeof document.createElementNS !== 'function') return;
var isHold = Boolean(noteInfo.isHold);
if (isHold) {
fadeLiveChantNote(null, true);
}
var noteType = isHold ? 'whole' : (noteInfo.noteType || 'quarter');
var isWhole = noteType === 'whole';
var isHalf = noteType === 'half';
var isEighth = noteType === 'eighth' || noteType === '16th';
var dp = noteDiatonicPos(noteInfo.step, noteInfo.octave, noteInfo.midi);
var y = notePitchToY(noteInfo.step, noteInfo.octave, noteInfo.midi);
var x = 74;
if (noteInfo.isAntiphon) {
var slot = (Number(noteInfo.noteIdx) || 0) % 8;
x = 68 + (slot / 7) * 184;
} else if (!isHold) {
var cnt = Math.max(1, Number(noteInfo.relCount) || 1);
var rIdx = Math.max(0, Math.min(cnt - 1, Number(noteInfo.relIdx) || 0));
x = cnt === 1 ? 202 : (152 + (rIdx / (cnt - 1)) * 96);
}
var g = document.createElementNS(SVG_NS, 'g');
g.setAttribute('class', 'od-live-note ' + (isHold ? 'is-hold' : 'is-cadence'));
if (noteIndex != null) g.setAttribute('data-note-id', String(noteIndex));
g.style.transformOrigin = x.toFixed(1) + 'px ' + y.toFixed(1) + 'px';
var halo = document.createElementNS(SVG_NS, 'circle');
halo.setAttribute('class', 'od-live-halo');
halo.setAttribute('cx', x.toFixed(1));
halo.setAttribute('cy', y.toFixed(1));
halo.setAttribute('r', isHold ? '15.5' : '13.5');
g.appendChild(halo);
var ledYs = getLedgerYs(dp);
for (var li = 0; li < ledYs.length; li++) {
var ledger = document.createElementNS(SVG_NS, 'line');
ledger.setAttribute('class', 'od-live-ledger');
ledger.setAttribute('x1', (x - 11).toFixed(1));
ledger.setAttribute('y1', String(ledYs[li]));
ledger.setAttribute('x2', (x + 11).toFixed(1));
ledger.setAttribute('y2', String(ledYs[li]));
g.appendChild(ledger);
}
var alter = Number(noteInfo.alter) || 0;
if (alter !== 0) {
var acc = document.createElementNS(SVG_NS, 'text');
acc.setAttribute('class', 'od-live-acc');
acc.setAttribute('x', (x - 14.5).toFixed(1));
acc.setAttribute('y', (y + 4).toFixed(1));
acc.textContent = alter > 0 ? '\u266f' : '\u266d';
g.appendChild(acc);
}
var hw = isWhole ? (isHold ? 6.6 : 5.8) : (isHalf ? 5.4 : (isEighth ? 5.1 : 5.3));
var hh = isWhole ? (isHold ? 4.3 : 3.8) : (isEighth ? 3.6 : 3.7);
if (isWhole) {
var bxL = (x - hw - 2.3).toFixed(1);
var bxR = (x + hw + 2.3).toFixed(1);
var by1 = (y - hh - 2.2).toFixed(1);
var by2 = (y + hh + 2.2).toFixed(1);
[bxL, bxR].forEach(function (bx) {
var bar = document.createElementNS(SVG_NS, 'line');
bar.setAttribute('class', 'od-neume-bar');
bar.setAttribute('x1', bx);
bar.setAttribute('y1', by1);
bar.setAttribute('x2', bx);
bar.setAttribute('y2', by2);
g.appendChild(bar);
});
}
var head = document.createElementNS(SVG_NS, 'path');
head.setAttribute('d', buildNeumePath(x, y, hw, hh));
if (isWhole) {
head.setAttribute('class', 'od-live-head-hold');
} else if (isHalf) {
head.setAttribute('class', 'od-live-head-half');
} else {
head.setAttribute('class', 'od-live-head');
}
g.appendChild(head);
if (!isHold && !isWhole) {
var stemDown = y <= 24;
var sx = stemDown ? (x - hw + 0.6) : (x + hw - 0.6);
var sy2 = stemDown ? Math.min(58, y + 20) : Math.max(4, y - 20);
var stem = document.createElementNS(SVG_NS, 'line');
stem.setAttribute('class', 'od-live-stem');
stem.setAttribute('x1', sx.toFixed(1));
stem.setAttribute('y1', y.toFixed(1));
stem.setAttribute('x2', sx.toFixed(1));
stem.setAttribute('y2', sy2.toFixed(1));
g.appendChild(stem);
if (isEighth) {
var flag = document.createElementNS(SVG_NS, 'path');
flag.setAttribute('class', 'od-live-flag');
flag.setAttribute(
'd',
stemDown
? ('M ' + sx.toFixed(1) + ' ' + sy2.toFixed(1) + ' C ' + (sx + 5.5).toFixed(1) + ' ' + (sy2 - 3.5).toFixed(1) + ', ' + (sx + 6.5).toFixed(1) + ' ' + (sy2 - 9.5).toFixed(1) + ', ' + (sx + 2.5).toFixed(1) + ' ' + (sy2 - 13.5).toFixed(1))
: ('M ' + sx.toFixed(1) + ' ' + sy2.toFixed(1) + ' C ' + (sx + 5.5).toFixed(1) + ' ' + (sy2 + 3.5).toFixed(1) + ', ' + (sx + 6.5).toFixed(1) + ' ' + (sy2 + 9.5).toFixed(1) + ', ' + (sx + 2.5).toFixed(1) + ' ' + (sy2 + 13.5).toFixed(1))
);
g.appendChild(flag);
}
}
layer.appendChild(g);
if (typeof requestAnimationFrame === 'function') {
requestAnimationFrame(function () {
g.classList.add('is-sounding');
});
} else {
g.classList.add('is-sounding');
}
}
function buildOrbInnerMarkup(isDone, isAntiphon) {
if (isAntiphon) {
var totalB = (chantState.antParsed && chantState.antParsed.totalBeats) ? Math.max(1, chantState.antParsed.totalBeats) : 1;
var progFrac = Math.max(0, Math.min(1, (chantState.antCursorBeat || 0) / totalB));
var dashOffset = (DIAMOND_PERIM * (1 - progFrac)).toFixed(2);
var diaGlyph =
'<svg class="od-orb-diamond-ico is-idle" viewBox="0 0 32 32" aria-hidden="true" focusable="false">' +
'<path d="M12.5 8.5 L23 16 L12.5 23.5 Z" fill="currentColor" stroke="currentColor" stroke-width="1.5" stroke-linejoin="round"/>' +
'</svg>' +
'<svg class="od-orb-diamond-ico is-playing" viewBox="0 0 32 32" aria-hidden="true" focusable="false">' +
'<path d="M16 4.5 L18.4 13.6 L27.5 16 L18.4 18.4 L16 27.5 L13.6 18.4 L4.5 16 L13.6 13.6 Z" fill="currentColor"/>' +
'<circle cx="16" cy="16" r="2.2" fill="#891527"/>' +
'</svg>';
return '' +
'<span class="od-orb-diamond-wave" aria-hidden="true"></span>' +
'<svg class="od-orb-diamond-svg" viewBox="0 0 100 100" aria-hidden="true" focusable="false">' +
'<path class="od-orb-diamond-track" d="M 50 6 L 94 50 L 50 94 L 6 50 Z" fill="none"/>' +
'<path class="od-orb-diamond-prog" d="M 50 6 L 94 50 L 50 94 L 6 50 Z" fill="none" stroke-dasharray="248.90" stroke-dashoffset="' + dashOffset + '"/>' +
'</svg>' +
'<span class="od-orb-diamond-core" aria-hidden="true">' + diaGlyph + '</span>';
}
var coreGraphic = isDone
? '<svg class="od-orb-done-ico" viewBox="0 0 24 24" aria-hidden="true" focusable="false">' +
'<path d="M4.5 11a7.5 7.5 0 1 1 2.1 5.2" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round"/>' +
'<path d="M4.5 6.5V11.2H9.2" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"/>' +
'</svg>'
: '<svg class="od-orb-pleats" viewBox="0 0 64 64" aria-hidden="true" focusable="false">' +
'<circle class="od-orb-pleat od-orb-pleat-3" cx="32" cy="32" r="22" fill="none"/>' +
'<path class="od-orb-rosette" d="M32 10 L35.2 28.8 L54 32 L35.2 35.2 L32 54 L28.8 35.2 L10 32 L28.8 28.8 Z" fill="none"/>' +
'<rect class="od-orb-rosette-dia" x="23" y="23" width="18" height="18" transform="rotate(45 32 32)" fill="none"/>' +
'<circle class="od-orb-pleat od-orb-pleat-2" cx="32" cy="32" r="14.5" fill="none"/>' +
'<circle class="od-orb-pleat od-orb-pleat-1" cx="32" cy="32" r="7.5" fill="none"/>' +
'<path class="od-orb-vents" d="M32 7v3.5M32 53.5V57M7 32h3.5M53.5 32H57" fill="none" stroke-linecap="round"/>' +
'<circle class="od-orb-nucleus" cx="32" cy="32" r="3.4"/>' +
'</svg>';
return '' +
'<span class="od-orb-wave od-orb-wave-1" aria-hidden="true"></span>' +
'<span class="od-orb-wave od-orb-wave-2" aria-hidden="true"></span>' +
'<span class="od-orb-wave od-orb-wave-3" aria-hidden="true"></span>' +
'<span class="od-orb-bloom" aria-hidden="true"></span>' +
'<svg class="od-orb-ring-svg" viewBox="0 0 100 100" aria-hidden="true" focusable="false">' +
'<circle class="od-orb-track" cx="50" cy="50" r="45" fill="none"/>' +
'<circle class="od-orb-air-arc" cx="50" cy="50" r="45" fill="none" stroke-dasharray="282.74" stroke-dashoffset="0"/>' +
'</svg>' +
'<span class="od-orb-core" aria-hidden="true">' + coreGraphic + '</span>';
}
function buildMedievalNeumePath(cx, cy, hw, hh) {
var tilt = hh * 0.18;
var bow = hh * 0.28;
var xL = (cx - hw).toFixed(1), xR = (cx + hw).toFixed(1);
var yTL = (cy - hh + tilt).toFixed(1), yTR = (cy - hh - tilt).toFixed(1);
var yBR = (cy + hh - tilt).toFixed(1), yBL = (cy + hh + tilt).toFixed(1);
var yTC = (cy - hh + bow).toFixed(1), yBC = (cy + hh - bow).toFixed(1);
var xC = cx.toFixed(1);
return 'M ' + xL + ' ' + yTL +
' Q ' + xC + ' ' + yTC + ', ' + xR + ' ' + yTR +
' L ' + xR + ' ' + yBR +
' Q ' + xC + ' ' + yBC + ', ' + xL + ' ' + yBL + ' Z';
}
function buildInclinatumDiamondPath(cx, cy, r) {
var c = r * 0.46;
return 'M ' + cx.toFixed(1) + ' ' + (cy - r).toFixed(1) +
' Q ' + (cx + c).toFixed(1) + ' ' + (cy - c).toFixed(1) + ', ' + (cx + r).toFixed(1) + ' ' + cy.toFixed(1) +
' Q ' + (cx + c).toFixed(1) + ' ' + (cy + c).toFixed(1) + ', ' + cx.toFixed(1) + ' ' + (cy + r).toFixed(1) +
' Q ' + (cx - c).toFixed(1) + ' ' + (cy + c).toFixed(1) + ', ' + (cx - r).toFixed(1) + ' ' + cy.toFixed(1) +
' Q ' + (cx - c).toFixed(1) + ' ' + (cy - c).toFixed(1) + ', ' + cx.toFixed(1) + ' ' + (cy - r).toFixed(1) + ' Z';
}
function replaceVerovioClefsWithHandDrawn(coordSvg) {
if (!coordSvg) return;
var staffs = coordSvg.querySelectorAll('g.staff');
for (var sIdx = 0; sIdx < staffs.length; sIdx++) {
var stEl = staffs[sIdx];
var lineTopY = Infinity;
var lineBotY = -Infinity;
for (var chIdx = 0; chIdx < stEl.children.length; chIdx++) {
var ch = stEl.children[chIdx];
if (!ch.tagName || ch.tagName.toLowerCase() !== 'path') continue;
try {
var pb = ch.getBBox();
if (pb.y < lineTopY) lineTopY = pb.y;
if (pb.y + pb.height > lineBotY) lineBotY = pb.y + pb.height;
} catch (_) {}
}
var staffH = lineBotY - lineTopY;
if (!isFinite(staffH) || staffH <= 0) continue;
var scale = staffH / 24;
var clefs = stEl.querySelectorAll('g.clef');
for (var cIdx = 0; cIdx < clefs.length; cIdx++) {
var clefEl = clefs[cIdx];
try {
var cb = clefEl.getBBox();
var targetCx = cb.x + cb.width * 0.5;
var tx = targetCx - 13.5 * scale;
var ty = lineTopY - 12 * scale;
while (clefEl.firstChild) clefEl.removeChild(clefEl.firstChild);
var handClef = document.createElementNS(SVG_NS, 'path');
handClef.setAttribute('class', 'kp-hand-clef');
handClef.setAttribute('d', TREBLE_CLEF_PATH_D);
handClef.setAttribute('fill', 'none');
handClef.setAttribute('stroke-width', '1.65');
handClef.setAttribute('stroke-linecap', 'round');
handClef.setAttribute('stroke-linejoin', 'round');
handClef.setAttribute('transform', 'translate(' + tx.toFixed(1) + ', ' + ty.toFixed(1) + ') scale(' + scale.toFixed(3) + ')');
clefEl.appendChild(handClef);
} catch (_) {}
}
}
}
function enhanceAntiphonScoreWithBall(containerEl, parsed, uidPrefix, isSingleLine) {
if (!containerEl || !parsed || !parsed.notes || !parsed.notes.length) return null;
var outerSvg = containerEl.querySelector('svg');
if (!outerSvg) return null;
var coordSvg = outerSvg.querySelector('svg.definition-scale') || outerSvg;
var staffNodes = coordSvg.querySelectorAll('g.staff > path');
var barNodes = coordSvg.querySelectorAll('g.barLine > path');
var harmNodes = coordSvg.querySelectorAll('g.harm');
var sysEls = Array.prototype.slice.call(coordSvg.querySelectorAll('g.system'));
var staffEls = Array.prototype.slice.call(coordSvg.querySelectorAll('g.staff'));
var noteEls = Array.prototype.slice.call(coordSvg.querySelectorAll('g.note'));
/* Pass 1: Pure READ of all bounding boxes (1 single SVG layout pass) */
var staffTopByIdx = staffEls.map(function (stEl) {
try { return stEl.getBBox().y; } catch (_) { return 900; }
});
var measured = noteEls.map(function (nEl, idx) {
var nh = nEl.querySelector('g.notehead') || nEl;
var rec = parsed.notes[idx];
var stEl = nEl.closest ? nEl.closest('g.staff') : null;
var staffIdx = stEl ? Math.max(0, staffEls.indexOf(stEl)) : 0;
var sysEl = nEl.closest ? nEl.closest('g.system') : null;
var systemIdx = sysEl ? Math.max(0, sysEls.indexOf(sysEl)) : 0;
var staffTopY = staffTopByIdx[staffIdx] != null ? staffTopByIdx[staffIdx] : 900;
try {
var bb = nh.getBBox();
if (!bb || (bb.width === 0 && bb.height === 0)) return { nh: nh, nEl: nEl, rec: rec, ok: false, staffTopY: staffTopY, systemIdx: systemIdx };
return { nh: nh, nEl: nEl, rec: rec, ok: true, x: bb.x, y: bb.y, w: bb.width, h: bb.height, staffTopY: staffTopY, systemIdx: systemIdx };
} catch (_) {
return { nh: nh, nEl: nEl, rec: rec, ok: false, staffTopY: staffTopY, systemIdx: systemIdx };
}
});
/* Pass 2: Pure WRITE of attributes, engraved ellipses, and pointer layer */
for (var si = 0; si < staffNodes.length; si++) staffNodes[si].classList.add('sl-ant-staff-line');
for (var bi = 0; bi < barNodes.length; bi++) barNodes[bi].classList.add('sl-ant-bar-line');
var harmOffset = isSingleLine ? -340 : -210;
for (var hi = 0; hi < harmNodes.length; hi++) harmNodes[hi].setAttribute('transform', 'translate(0, ' + harmOffset + ')');
var vbX = 0, vbW = 1000;
var vbAttr = coordSvg.getAttribute('viewBox');
if (vbAttr) {
var nums = vbAttr.trim().split(/[\s,]+/).map(Number);
if (nums.length === 4 && nums.every(isFinite)) {
var extraTop = isSingleLine ? 480 : 360;
vbX = nums[0];
vbW = nums[2];
coordSvg.setAttribute('viewBox', nums[0] + ' ' + (nums[1] - extraTop) + ' ' + nums[2] + ' ' + (nums[3] + extraTop));
var hAttr = outerSvg.getAttribute('height');
if (hAttr && hAttr.slice(-2) === 'px') {
var oldH = parseFloat(hAttr);
if (oldH > 0) outerSvg.setAttribute('height', Math.round(oldH * ((nums[3] + extraTop) / nums[3])) + 'px');
}
}
}
var ballCoords = measured.map(function (m) {
if (!m.ok) return { cx: 500, restY: m.staffTopY - 140, nhCy: m.staffTopY, systemIdx: m.systemIdx };
var cx = m.x + m.w * 0.5;
var nhCy = m.y + m.h * 0.5;
var isHollow = Boolean(m.rec && (m.rec.noteType === 'whole' || m.rec.noteType === 'half'));
if (m.nh !== m.nEl) {
var rx = Math.max(105, m.w * 0.46);
var ry = Math.max(76, m.h * 0.38);
var ell = document.createElementNS(SVG_NS, 'ellipse');
ell.setAttribute('cx', cx.toFixed(1));
ell.setAttribute('cy', nhCy.toFixed(1));
ell.setAttribute('rx', rx.toFixed(1));
ell.setAttribute('ry', ry.toFixed(1));
ell.setAttribute('transform', 'rotate(-18 ' + cx.toFixed(1) + ' ' + nhCy.toFixed(1) + ')');
if (isHollow) {
ell.setAttribute('fill', 'none');
ell.setAttribute('stroke', 'currentColor');
ell.setAttribute('stroke-width', '34');
ell.setAttribute('class', 'kp-neume-head is-hollow');
} else {
ell.setAttribute('fill', 'currentColor');
ell.setAttribute('class', 'kp-neume-head');
}
m.nh.textContent = '';
m.nh.appendChild(ell);
}
var restY = isSingleLine
? Math.min(m.staffTopY - 145, m.y - 170)
: Math.min(m.staffTopY - 110, m.y - 135);
return { cx: cx, restY: restY, nhCy: nhCy, systemIdx: m.systemIdx };
});
var layer = document.createElementNS(SVG_NS, 'g');
layer.setAttribute('class', 'sl-ball-layer');
layer.style.pointerEvents = 'none';
var flightArc = document.createElementNS(SVG_NS, 'path');
flightArc.setAttribute('fill', 'none');
flightArc.setAttribute('stroke', 'rgba(181, 141, 61, 0.36)');
flightArc.setAttribute('stroke-width', '16');
flightArc.setAttribute('stroke-dasharray', '34 28');
flightArc.setAttribute('stroke-linecap', 'round');
layer.appendChild(flightArc);
var guideLine = document.createElementNS(SVG_NS, 'line');
guideLine.setAttribute('stroke', 'rgba(181, 141, 61, 0.46)');
guideLine.setAttribute('stroke-width', '16');
guideLine.setAttribute('stroke-dasharray', '38 28');
guideLine.setAttribute('stroke-linecap', 'round');
layer.appendChild(guideLine);
var ballOrb = document.createElementNS(SVG_NS, 'g');
ballOrb.innerHTML =
'<path d="M -85 -70 L 85 -70 L 0 55 Z" fill="#b31038"/>' +
'<rect x="-85" y="-102" width="170" height="18" fill="#231f20"/>';
layer.appendChild(ballOrb);
coordSvg.appendChild(layer);
outerSvg.setAttribute('data-hl-mode', 'hl');
var rig = {
parsed: parsed,
noteEls: noteEls,
ballCoords: ballCoords,
ballOrb: ballOrb,
ballAura: null,
guideLine: guideLine,
flightArc: flightArc,
vbX: vbX,
vbW: vbW,
isSingleLine: Boolean(isSingleLine),
scrollHost: isSingleLine ? containerEl : null
};
positionAntiphonBall(rig, 0, false);
return rig;
}
function positionAntiphonBall(rig, cursorBeat, isPlaying, nextNotePtr) {
if (!rig || !rig.ballCoords.length || !rig.ballOrb || !rig.parsed) return;
var pts = rig.ballCoords;
var notes = rig.parsed.notes;
var noteEls = rig.noteEls;
var k = 0;
if (isPlaying) {
for (var i = 0; i < notes.length; i++) {
if (notes[i].startBeat <= cursorBeat + 0.001) k = i;
else break;
}
}
var ptr = nextNotePtr != null ? Math.min(pts.length, Math.max(0, Number(nextNotePtr) || 0)) : 0;
for (var ni = 0; ni < noteEls.length; ni++) {
var el = noteEls[ni];
if (!el) continue;
if (isPlaying) {
el.classList.toggle('is-sung', ni < k);
el.classList.toggle('is-playing', ni === k);
} else {
el.classList.toggle('is-sung', ni < ptr);
el.classList.remove('is-playing');
}
}
var bx = pts[0].cx, by = pts[0].restY, targetNhY = pts[0].nhCy;
var sx = 1, sy = 1, tiltDeg = 0;
var reduced = prefersReducedMotion();
if (!isPlaying || reduced) {
var restIdx = isPlaying ? k : Math.min(pts.length - 1, ptr);
bx = pts[restIdx].cx;
by = pts[restIdx].restY;
targetNhY = pts[restIdx].nhCy;
if (rig.flightArc) rig.flightArc.setAttribute('d', '');
} else {
var pt0 = pts[k];
if (k < notes.length - 1) {
var pt1 = pts[k + 1];
var sameSystem = rig.isSingleLine || (pt0.systemIdx === pt1.systemIdx && pt1.cx >= pt0.cx - 40);
var p0 = notes[k].startBeat;
var p1 = notes[k + 1].startBeat;
var span = Math.max(0.05, p1 - p0);
var u = Math.max(0, Math.min(1, (cursorBeat - p0) / span));
if (sameSystem) {
bx = pt0.cx + (pt1.cx - pt0.cx) * u;
var baseLineY = pt0.restY + (pt1.restY - pt0.restY) * u;
var isTieGlide = Boolean(notes[k + 1].isTieStop);
var arcHeight = rig.isSingleLine
? (isTieGlide ? 85 : Math.max(195, Math.min(345, 180 + 75 * span)))
: (isTieGlide ? 65 : Math.max(145, Math.min(245, 135 + 55 * span)));
by = baseLineY - 4 * arcHeight * u * (1 - u);
targetNhY = u < 0.5 ? pt0.nhCy : pt1.nhCy;
tiltDeg = isTieGlide ? 0 : ((0.5 - u) * -14);
if (rig.flightArc) {
var ctrlX = (pt0.cx + pt1.cx) * 0.5;
var ctrlY = (pt0.restY + pt1.restY) * 0.5 - 2 * arcHeight;
rig.flightArc.setAttribute('d', 'M ' + pt0.cx.toFixed(1) + ' ' + pt0.restY.toFixed(1) + ' Q ' + ctrlX.toFixed(1) + ' ' + ctrlY.toFixed(1) + ', ' + pt1.cx.toFixed(1) + ' ' + pt1.restY.toFixed(1));
}
if (!isTieGlide && u < 0.15) {
var imp = 1 - u / 0.15;
sx = 1 + 0.14 * imp;
sy = 1 - 0.12 * imp;
}
} else {
bx = pt0.cx;
by = pt0.restY;
targetNhY = pt0.nhCy;
if (rig.flightArc) rig.flightArc.setAttribute('d', '');
}
} else {
var lastP0 = notes[k].startBeat;
var lastSpan = Math.max(0.25, (rig.parsed.totalBeats || (lastP0 + 1)) - lastP0);
var lastU = Math.max(0, Math.min(1, (cursorBeat - lastP0) / lastSpan));
var hopU = Math.min(1, lastU * 2.2);
bx = pt0.cx;
by = pt0.restY - 4 * 125 * hopU * (1 - hopU);
targetNhY = pt0.nhCy;
if (rig.flightArc) rig.flightArc.setAttribute('d', '');
}
}
if (rig.ballAura) {
rig.ballAura.setAttribute('r', isPlaying ? '275' : '225');
}
rig.ballOrb.setAttribute('transform', 'translate(' + bx.toFixed(1) + ', ' + by.toFixed(1) + ') rotate(' + tiltDeg.toFixed(1) + ') scale(' + sx.toFixed(3) + ', ' + sy.toFixed(3) + ')');
if (rig.guideLine) {
rig.guideLine.setAttribute('x1', bx.toFixed(1));
rig.guideLine.setAttribute('y1', (by + 138).toFixed(1));
rig.guideLine.setAttribute('x2', bx.toFixed(1));
rig.guideLine.setAttribute('y2', (targetNhY - 82).toFixed(1));
}
if (rig.isSingleLine && rig.scrollHost && rig.vbW > 0) {
var host = rig.scrollHost;
var maxScroll = host.scrollWidth - host.clientWidth;
if (maxScroll > 8) {
if (!isPlaying && ptr === 0 && cursorBeat <= 0.02) {
host.scrollLeft = 0;
} else {
var fracX = Math.max(0, Math.min(1, (bx - rig.vbX) / rig.vbW));
var px = fracX * host.scrollWidth;
var desired = Math.max(0, Math.min(maxScroll, px - host.clientWidth * 0.42));
host.scrollLeft += (desired - host.scrollLeft) * 0.18;
}
}
}
}
function renderAntiphonKaraokePhrase(parsed, activeSylIdx) {
if (!parsed || !parsed.sylTokens || !parsed.sylTokens.length) return '';
var tokens = parsed.sylTokens;
var out = [];
for (var i = 0; i < tokens.length; i++) {
var tok = tokens[i];
var prefix = (i > 0 && !tok.joinPrev) ? ' ' : '';
var cls = 'kp-syl';
if (activeSylIdx >= 0) {
if (i < activeSylIdx) cls += ' is-sung';
else if (i === activeSylIdx) cls += ' is-current';
}
out.push(prefix + '<span class="' + cls + '">' + escapeHtml(tok.text) + '</span>');
}
return out.join('');
}
function syncAntiphonKaraokeSyl(activeSylIdx) {
if (activeSylIdx === chantState.antBallActiveSyl) return;
chantState.antBallActiveSyl = activeSylIdx;
var phraseEl = els.chantDock ? els.chantDock.querySelector('[data-od="dock-phrase"]') : null;
if (!phraseEl) return;
var sylEls = phraseEl.querySelectorAll('.kp-syl');
if (!sylEls.length) return;
for (var i = 0; i < sylEls.length; i++) {
sylEls[i].classList.toggle('is-sung', activeSylIdx >= 0 && i < activeSylIdx);
sylEls[i].classList.toggle('is-current', activeSylIdx >= 0 && i === activeSylIdx);
}
}
function stopAntiphonBallLoop(resetToStart) {
if (chantState.antBallRaf != null && typeof cancelAnimationFrame === 'function') {
cancelAnimationFrame(chantState.antBallRaf);
}
chantState.antBallRaf = null;
chantState.antBallTiming = null;
if (resetToStart) {
syncAntiphonKaraokeSyl(-1);
if (chantState.dockAntBallRig) positionAntiphonBall(chantState.dockAntBallRig, 0, false);
if (chantState.inlineAntBallRig) positionAntiphonBall(chantState.inlineAntBallRig, 0, false);
}
}
function startAntiphonBallLoop(parsed, timingInfo) {
stopAntiphonBallLoop(false);
if (!parsed || !parsed.notes || !parsed.notes.length || !timingInfo) return;
var nowFn = (typeof performance !== 'undefined' && performance.now) ? function () { return performance.now(); } : function () { return Date.now(); };
chantState.antBallStartPerf = nowFn();
chantState.antBallTiming = timingInfo;
chantState.antBallActiveSyl = -1;
syncAntiphonKaraokeSyl(-1);
function tick() {
var tInfo = chantState.antBallTiming;
if (!tInfo) {
chantState.antBallRaf = null;
return;
}
var player = getPianoPlayer();
var audioNow = (player && typeof player.getVisualAudioTime === 'function')
? player.getVisualAudioTime()
: ((player && typeof player.getAudioTime === 'function') ? player.getAudioTime() : 0);
var elapsedSec = (audioNow > 0 && tInfo.startAudioTime > 0)
? (audioNow - tInfo.startAudioTime)
: ((nowFn() - chantState.antBallStartPerf) / 1000 - 0.04);
var cursorBeat = Math.max(0, elapsedSec / (tInfo.secPerBeat || 0.57));
var k = 0;
for (var i = 0; i < parsed.notes.length; i++) {
if (parsed.notes[i].startBeat <= cursorBeat + 0.001) k = i;
else break;
}
var activeSyl = (parsed.notes[k] && parsed.notes[k].sylIdx >= 0) ? parsed.notes[k].sylIdx : -1;
syncAntiphonKaraokeSyl(activeSyl);
if (chantState.dockAntBallRig) positionAntiphonBall(chantState.dockAntBallRig, cursorBeat, true);
if (chantState.inlineAntBallRig) positionAntiphonBall(chantState.inlineAntBallRig, cursorBeat, true);
if (cursorBeat <= (parsed.totalBeats || 16) + 0.6 && typeof requestAnimationFrame === 'function') {
chantState.antBallRaf = requestAnimationFrame(tick);
} else {
chantState.antBallRaf = null;
}
}
if (typeof requestAnimationFrame === 'function') {
chantState.antBallRaf = requestAnimationFrame(tick);
}
}
async function mountDockAntiphonScore() {
var antKey = chantState.antKey;
if (!antKey || !els.chantDock) return;
var scrollEl = els.chantDock.querySelector('[data-od="ant-dock-scroll"]');
if (!scrollEl) return;
try {
var res = await Promise.all([
ensureVerovio(),
getMusicAssets(),
ensureChantAntiphonParsed()
]);
var tk = res[0];
var assets = res[1];
var parsed = res[2];
var liveScrollEl = els.chantDock ? els.chantDock.querySelector('[data-od="ant-dock-scroll"]') : null;
if (!liveScrollEl || chantState.antKey !== antKey) return;
var xml = assets && assets.antiphons && assets.antiphons[antKey];
if (!xml || !parsed || !parsed.notes || !parsed.notes.length) {
liveScrollEl.innerHTML = '';
return;
}
var rendered = renderAntiphonRibbonSvg(tk, antKey, xml);
liveScrollEl.innerHTML = rendered.svgHtml;
chantState.dockAntKeyRendered = antKey;
chantState.dockAntBallRig = enhanceAntiphonScoreWithBall(liveScrollEl, parsed, 'dock', true);
bindScoreClicks(liveScrollEl, parsed, rendered.noteMidiById);
var phraseTxtEl = els.chantDock ? els.chantDock.querySelector('[data-od="dock-phrase"] .od-chant-phrase-txt') : null;
if (phraseTxtEl && parsed.sylTokens && parsed.sylTokens.length) {
phraseTxtEl.innerHTML = renderAntiphonKaraokePhrase(parsed, chantState.antBallActiveSyl);
}
if (chantState.antHolding && chantState.dockAntBallRig) {
positionAntiphonBall(chantState.dockAntBallRig, chantState.antCursorBeat, true, chantState.antNextNotePtr);
} else if (chantState.phase === 'antiphon-playing' && chantState.antBallTiming && chantState.dockAntBallRig) {
var player = getPianoPlayer();
var audioNow = (player && typeof player.getAudioTime === 'function') ? player.getAudioTime() : 0;
var tInfo = chantState.antBallTiming;
var elapsedSec = (audioNow > 0 && tInfo.startAudioTime > 0) ? (audioNow - tInfo.startAudioTime) : 0;
positionAntiphonBall(chantState.dockAntBallRig, Math.max(0, elapsedSec / (tInfo.secPerBeat || 0.57)), true);
} else if (chantState.dockAntBallRig) {
positionAntiphonBall(chantState.dockAntBallRig, chantState.antCursorBeat, false, chantState.antNextNotePtr);
}
} catch (_) {
var errEl = els.chantDock ? els.chantDock.querySelector('[data-od="ant-dock-scroll"]') : null;
if (errEl && errEl.innerHTML.indexOf('<svg') === -1) {
errEl.innerHTML = '<div class="od-score-loading">Ant\u00edfona lista para escuchar.</div>';
}
}
}
function syncChantDockInPlace() {
if (!els.chantDock || !chantState.steps.length) {
renderChantDock();
return;
}
var total = chantState.steps.length;
var isDone = chantState.phase === 'done' || chantState.stepIdx >= total;
var holdBtn = els.chantDock.querySelector('[data-od-chant="hold-btn"]');
var curIdx = Math.min(chantState.stepIdx, total - 1);
var curStep = chantState.steps[curIdx];
var isAntStep = Boolean(!isDone && curStep && curStep.kind === 'antiphon');
var isAntPlaying = isAntStep && chantState.phase === 'antiphon-playing';
if (!holdBtn || isDone !== holdBtn.classList.contains('is-done') || isAntStep !== holdBtn.classList.contains('is-antiphon') || isAntPlaying !== holdBtn.classList.contains('is-antiphon-playing') || (isAntStep && chantState.dockAntKeyRendered !== chantState.antKey)) {
renderChantDock();
return;
}
var modeTitle = MODE_LABELS[chantState.modeKey] || chantState.modeKey;
var partRoman = isAntStep ? 'A' : (PART_NUMERALS[curStep.measureIdx % 4] || String(curStep.measureIdx + 1));
var partLabel = isAntStep
? ('Ant\u00edfona \u00b7 ' + (chantState.stepIdx + 1) + '/' + total)
: ('Parte ' + partRoman + ' \u00b7 ' + (chantState.stepIdx + 1) + '/' + total);
var pct = Math.min(100, Math.round((chantState.stepIdx / total) * 100));
var pFill = els.chantDock.querySelector('.od-chant-progress-fill');
if (pFill) pFill.style.width = pct + '%';
var statusEl = els.chantDock.querySelector('.od-chant-status');
if (statusEl) {
statusEl.innerHTML = escapeHtml(partLabel) + '<span class="od-chant-meta">\u00b7 ' + escapeHtml(modeTitle) + '</span>';
}
var phraseEl = els.chantDock.querySelector('[data-od="dock-phrase"]');
if (phraseEl) {
phraseEl.classList.remove('is-done', 'is-holding', 'is-releasing', 'is-antiphon-playing');
if (isAntStep && chantState.antParsed && chantState.antParsed.sylTokens && chantState.antParsed.sylTokens.length) {
phraseEl.innerHTML = '<span class="od-part-badge">A</span>' +
'<span class="od-chant-phrase-txt">' + renderAntiphonKaraokePhrase(chantState.antParsed, -1) + '</span>';
} else {
phraseEl.innerHTML = '<span class="od-part-badge">' + escapeHtml(partRoman) + '</span>' +
'<span class="od-chant-phrase-txt"><span class="od-seg-hold">' + (curStep.holdHtml || '') + '</span><span class="od-seg-release">' + (curStep.releaseHtml || '') + '</span></span>';
}
}
holdBtn.classList.remove('is-holding', 'is-releasing', 'is-note-pulse', 'is-antiphon-playing');
holdBtn.setAttribute('aria-label', getOrbAriaLabel(false, isAntStep));
clearLiveChantNotes(true);
if (isAntStep) {
if (chantState.dockAntBallRig) positionAntiphonBall(chantState.dockAntBallRig, chantState.antCursorBeat, false, chantState.antNextNotePtr);
else mountDockAntiphonScore();
} else {
updateGhostCueNote();
}
syncDockVisibility();
updateHalfLineVisuals();
}
function renderChantDock() {
if (!els.chantDock) return;
var hasSteps = chantState.steps.length > 0 && Boolean(chantState.modeKey);
if (!state.instrumentMode || !hasSteps) {
stopBellowsAnim();
stopAntiphonProgress();
stopAntiphonBallLoop(false);
stopAntiphonHold(true);
chantState.dockAntBallRig = null;
chantState.dockAntKeyRendered = null;
chantState.bellowsAir = 1;
els.chantDock.classList.remove('is-visible');
els.chantDock.innerHTML = '';
root.classList.remove('has-chant-dock');
return;
}
var total = chantState.steps.length;
var isDone = chantState.phase === 'done' || chantState.stepIdx >= total;
var curIdx = Math.min(chantState.stepIdx, total - 1);
var curStep = chantState.steps[curIdx];
var isAntStep = Boolean(!isDone && curStep && curStep.kind === 'antiphon');
var isAntPlaying = isAntStep && Boolean(chantState.antHolding);
var locked = isAntiphonLocked();
var modeTitle = MODE_LABELS[chantState.modeKey] || chantState.modeKey;
var partRoman = isAntStep ? 'A' : (PART_NUMERALS[curStep.measureIdx % 4] || String(curStep.measureIdx + 1));
var partLabel = isDone
? 'Salmo completado (' + total + '/' + total + ')'
: (isAntStep
? ('Ant\u00edfona \u00b7 ' + (chantState.stepIdx + 1) + '/' + total)
: ('Parte ' + partRoman + ' \u00b7 ' + (chantState.stepIdx + 1) + '/' + total));
var pct = Math.min(100, Math.round(((isDone ? total : chantState.stepIdx) / total) * 100));
var orbClass = 'od-chant-orb';
if (isDone) orbClass += ' is-done';
else if (isAntStep) {
orbClass += ' is-antiphon';
if (isAntPlaying) orbClass += ' is-antiphon-playing';
} else if (chantState.phase === 'holding') orbClass += ' is-holding';
else if (chantState.phase === 'releasing') orbClass += ' is-releasing';
var hasAnt = Boolean(chantState.antKey && chantState.antText);
var tipHtml = chantState.tipOpen
? '<div class="od-chant-tip">' +
'<span>' +
(isAntStep
? (state.chantInputMode === 'tap'
? 'Toca el rombo para cantar la ant\u00edfona; la gema saltar\u00e1 sobre cada neuma junto con las s\u00edlabas.'
: 'Mant\u00e9n el rombo presionado (o Espacio) mientras cantas la ant\u00edfona; su\u00e9ltalo para pausar en cualquier nota.')
: (state.chantInputMode === 'tap'
? 'Toca el fuelle para sostener el tono hasta la marca <b>|</b> y vuelve a tocar para escuchar la cadencia y avanzar.'
: 'Mant\u00e9n el fuelle presionado mientras cantas hasta <b>|</b>; su\u00e9ltalo para que respire con la cadencia y avance.')) +
'</span>' +
'<button type="button" class="od-pill-btn" data-od-chant="dismiss-tip">Entendido</button>' +
'</div>'
: '';
var curTempo = CHANT_TEMPOS[state.chantTempo] || CHANT_TEMPOS.normal;
var optsTrayHtml = chantState.optsOpen
? '<div class="od-chant-opts-tray">' +
'<button type="button" class="od-chant-chip' + (state.chantInputMode === 'tap' ? ' is-active' : '') + '" data-od-chant="toggle-input" title="Alternar entre mantener presionado o tocar para avanzar">' +
(state.chantInputMode === 'tap' ? 'Tocar' : 'Mantener') +
'</button>' +
'<button type="button" class="od-chant-chip" data-od-chant="cycle-tempo" title="Velocidad de la cadencia">' +
'\u2669 ' + escapeHtml(curTempo.label) +
'</button>' +
'<button type="button" class="od-chant-chip' + (state.chantChords ? ' is-active' : '') + '" data-od-chant="toggle-chords" title="Activar o desactivar acordes">Acordes</button>' +
'<button type="button" class="od-chant-chip" data-od-chant="reset-step" title="Volver al inicio del Salmo">\u21ba Reiniciar</button>' +
'<button type="button" class="od-chant-chip' + (chantState.tipOpen ? ' is-active' : '') + '" data-od-chant="toggle-tip" title="C\u00f3mo usar">?</button>' +
'</div>'
: '';
var phraseInner = (isAntStep && chantState.antParsed && chantState.antParsed.sylTokens && chantState.antParsed.sylTokens.length)
? renderAntiphonKaraokePhrase(chantState.antParsed, chantState.antBallActiveSyl)
: ('<span class="od-seg-hold">' + (curStep.holdHtml || '') + '</span><span class="od-seg-release">' + (curStep.releaseHtml || '') + '</span>');
var phraseHtml = isDone
? '<div class="od-chant-phrase-bar is-done" data-od="dock-phrase"><span class="od-part-badge">\u2713</span><span>Salmo y Gloria Patri completados</span></div>'
: '<div class="od-chant-phrase-bar' + (isAntStep ? ' is-antiphon' : '') + '" data-od="dock-phrase">' +
'<span class="od-part-badge">' + escapeHtml(partRoman) + '</span>' +
'<span class="od-chant-phrase-txt">' + phraseInner + '</span>' +
'</div>';
var useAntStage = Boolean(isAntStep && hasAnt);
var stageHtml = useAntStage
? '<div class="od-ant-dock-stage" data-od="ant-dock-stage">' +
'<div class="od-ant-dock-scroll" data-od="ant-dock-scroll"><div class="od-score-loading">Cargando partitura de la ant\u00edfona...</div></div>' +
'</div>'
: buildNoteStageMarkup();
var antPlayingBtn = Boolean(locked || els.chantDock.querySelector('[data-od-chant="play-ant"].is-playing') || (els.psalmSection && els.psalmSection.querySelector('.od-ant-inline-play.is-playing')));
var slidersSvg = '<svg viewBox="0 0 24 24" width="15" height="15" aria-hidden="true" focusable="false"><path d="M4 7h10M18 7h2M4 12h4M12 12h8M4 17h12M20 17h0" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linecap="round"/><circle cx="16" cy="7" r="2" fill="none" stroke="currentColor" stroke-width="1.8"/><circle cx="10" cy="12" r="2" fill="none" stroke="currentColor" stroke-width="1.8"/><circle cx="18" cy="17" r="2" fill="none" stroke="currentColor" stroke-width="1.8"/></svg>';
var doodleHtml = (PSALTER_DAVID_URI && PSALTER_DAVID_URI.indexOf('data:image/') === 0)
? '<img class="od-psalter-doodle" src="' + PSALTER_DAVID_URI + '" alt="" aria-hidden="true" draggable="false"/>'
: '';
els.chantDock.innerHTML =
buildPsalterCornersMarkup() +
doodleHtml +
'<div class="od-chant-progress" aria-hidden="true"><div class="od-chant-progress-fill" style="width:' + pct + '%"></div></div>' +
'<div class="od-chant-dock-top">' +
'<div class="od-chant-status">' + escapeHtml(partLabel) + '<span class="od-chant-meta">\u00b7 ' + escapeHtml(modeTitle) + '</span></div>' +
'<div class="od-chant-mini-tools">' +
'<button type="button" class="od-icon-btn' + (locked ? ' is-locked' : '') + '" data-od-chant="prev-step" title="Verso anterior" aria-label="Verso anterior"' + (locked ? ' aria-disabled="true"' : '') + '>\u2039</button>' +
'<button type="button" class="od-icon-btn' + (locked ? ' is-locked' : '') + '" data-od-chant="next-step" title="Siguiente verso" aria-label="Siguiente verso"' + (locked ? ' aria-disabled="true"' : '') + '>\u203a</button>' +
'<span class="od-chant-tools-sep" aria-hidden="true"></span>' +
(hasAnt ? '<button type="button" class="od-icon-btn' + (antPlayingBtn ? ' is-playing' : '') + (locked ? ' is-locked' : '') + '" data-od-chant="play-ant" title="' + (antPlayingBtn ? 'Ant\u00edfona sonando' : 'Escuchar Ant\u00edfona') + '" aria-label="' + (antPlayingBtn ? 'Ant\u00edfona sonando' : 'Escuchar Ant\u00edfona') + '"' + (locked ? ' aria-disabled="true"' : '') + '>' + (antPlayingBtn ? '\u25a0' : '\u266a') + '</button>' : '') +
'<button type="button" class="od-icon-btn' + (chantState.optsOpen ? ' is-active' : '') + '" data-od-chant="toggle-opts" title="Opciones del instrumento" aria-label="Opciones del instrumento">' + slidersSvg + '</button>' +
'<button type="button" class="od-icon-btn" data-od-chant="minimize" title="Minimizar o mostrar reproductor" aria-label="Minimizar o mostrar reproductor">' + (chantState.dockMinimized ? '\u25b4' : '\u25be') + '</button>' +
'<button type="button" class="od-icon-btn" data-od-chant="close-mode" title="Salir del Modo Instrumento" aria-label="Salir del Modo Instrumento">\u00d7</button>' +
'</div>' +
'</div>' +
'<div class="od-chant-dock-body">' +
optsTrayHtml +
tipHtml +
stageHtml +
phraseHtml +
'<div class="od-chant-stage">' +
'<button type="button" class="' + orbClass + '" data-od-chant="hold-btn" aria-label="' + escapeHtml(getOrbAriaLabel(isDone, isAntStep)) + '">' +
buildOrbInnerMarkup(isDone, isAntStep) +
'</button>' +
'</div>' +
'</div>';
if (!isAntStep) {
chantState.dockAntBallRig = null;
chantState.dockAntKeyRendered = null;
applyBellowsVisuals(chantState.bellowsAir || 1, 1);
}
syncDockVisibility();
updateHalfLineVisuals();
if (useAntStage) {
mountDockAntiphonScore();
} else if (!isAntStep) {
if (chantState.toneMeasures) updateGhostCueNote();
else if (chantState.modeKey) ensureChantToneMeasures().then(function () { updateGhostCueNote(); }).catch(function () {});
}
}
function isSalterioTabVisible() {
  var hostView = document.getElementById('hmViewSalterio');
  return !hostView || !hostView.hidden;
}
function checkPsalmInViewport() {
if (!isSalterioTabVisible() || !els.psalmSection) return false;
var rect = els.psalmSection.getBoundingClientRect();
if (rect.width === 0 && rect.height === 0) return false;
var vh = window.innerHeight || 800;
return rect.bottom > 90 && rect.top < vh - 50;
}
function syncDockVisibility() {
if (!els.chantDock) return;
var hasSteps = chantState.steps.length > 0 && Boolean(chantState.modeKey);
var visible = Boolean(isSalterioTabVisible() && state.psalmOpen && state.instrumentMode && hasSteps && chantState.psalmInView);
els.chantDock.classList.toggle('is-visible', visible);
els.chantDock.classList.toggle('is-minimized', Boolean(chantState.dockMinimized));
var pMinBtn = els.chantDock.querySelector('[data-od-chant="minimize"]');
if (pMinBtn) pMinBtn.textContent = chantState.dockMinimized ? '\u25b4' : '\u25be';
root.classList.toggle('has-chant-dock', visible && !chantState.dockMinimized);
var hmHost = document.getElementById('himnario-app');
if (hmHost) {
hmHost.classList.toggle('has-salterio-dock-pad', visible && !chantState.dockMinimized);
if (visible && !chantState.dockMinimized) hmHost.style.setProperty('--sl-active-dock-h', (els.chantDock.offsetHeight || 220) + 'px');
else hmHost.style.removeProperty('--sl-active-dock-h');
}
syncWakeLock();
if (!visible) {
var player = getPianoPlayer();
if (chantState.antHolding) {
stopAntiphonHold(true);
} else if (chantState.phase === 'holding' || chantState.phase === 'antiphon-playing') {
chantState.phase = 'idle';
chantState.activePointerId = null;
stopBellowsAnim();
stopAntiphonProgress();
stopAntiphonBallLoop(true);
triggerChantHaptic(0);
chantState.bellowsAir = 1;
applyBellowsVisuals(1, 1);
clearLiveChantNotes(true);
if (player) player.stopScore();
clearScoreHighlights(chantState.toneScoreDomId || 'dock-tone');
clearScoreHighlights(chantState.antScoreDomId);
syncAntiphonButtons(false);
updateHalfLineVisuals();
}
}
}
async function ensureChantToneMeasures() {
if (chantState.toneMeasures) return chantState.toneMeasures;
var player = getPianoPlayer();
if (!player || !chantState.modeKey) return null;
var assets = await getMusicAssets();
var xml = assets.tones && assets.tones[chantState.modeKey];
if (!xml) return null;
chantState.toneMeasures = player.parsePsalmToneMeasures(xml);
return chantState.toneMeasures;
}
async function ensureChantAntiphonParsed() {
if (chantState.antParsed) return chantState.antParsed;
var player = getPianoPlayer();
if (!player || !chantState.antKey) return null;
var cached = verovioState.parsedScoreCache && verovioState.parsedScoreCache[chantState.antKey];
if (cached) {
chantState.antParsed = cached;
return cached;
}
var assets = await getMusicAssets();
var xml = assets.antiphons && assets.antiphons[chantState.antKey];
if (!xml) return null;
var parsed = player.parseMusicXmlScore(xml);
verovioState.parsedScoreCache[chantState.antKey] = parsed;
chantState.antParsed = parsed;
return parsed;
}
function clearPendingAntHarmTimers() {
var list = chantState.antPendingHarmTimers || [];
for (var i = 0; i < list.length; i++) clearTimeout(list[i]);
chantState.antPendingHarmTimers = [];
}
function updateDiamondProgress(frac) {
var progEl = els.chantDock ? els.chantDock.querySelector('.od-orb-diamond-prog') : null;
if (progEl) {
var clamped = Math.max(0, Math.min(1, Number(frac) || 0));
progEl.style.strokeDashoffset = (DIAMOND_PERIM * (1 - clamped)).toFixed(2);
}
}
function settleAntiphonVisuals() {
clearPendingAntHarmTimers();
var rigs = [chantState.dockAntBallRig, chantState.inlineAntBallRig];
for (var r = 0; r < rigs.length; r++) {
var rig = rigs[r];
if (!rig) continue;
for (var i = 0; i < rig.noteEls.length; i++) {
var nEl = rig.noteEls[i];
if (nEl && nEl.classList.contains('is-playing')) {
nEl.classList.remove('is-playing');
nEl.classList.add('is-sung');
}
}
if (rig.flightArc) rig.flightArc.setAttribute('d', '');
}
clearScoreHighlights(chantState.antScoreDomId);
}
function resetAntiphonCursor() {
if (chantState.antCueTimer) {
clearTimeout(chantState.antCueTimer);
chantState.antCueTimer = null;
}
if (chantState.antTickInterval) {
clearInterval(chantState.antTickInterval);
chantState.antTickInterval = null;
}
if (chantState.antBallRaf != null && typeof cancelAnimationFrame === 'function') {
cancelAnimationFrame(chantState.antBallRaf);
chantState.antBallRaf = null;
}
clearPendingAntHarmTimers();
chantState.antHolding = false;
chantState.antCursorBeat = 0;
chantState.antNextNotePtr = 0;
chantState.antNextHarmPtr = 0;
chantState.antBallActiveSyl = -1;
syncAntiphonKaraokeSyl(-1);
updateDiamondProgress(0);
if (chantState.dockAntBallRig) positionAntiphonBall(chantState.dockAntBallRig, 0, false, 0);
if (chantState.inlineAntBallRig) positionAntiphonBall(chantState.inlineAntBallRig, 0, false, 0);
}
function finishAntiphonAndAdvance() {
var player = getPianoPlayer();
if (chantState.antCueTimer) {
clearTimeout(chantState.antCueTimer);
chantState.antCueTimer = null;
}
if (chantState.antTickInterval) {
clearInterval(chantState.antTickInterval);
chantState.antTickInterval = null;
}
if (chantState.antBallRaf != null && typeof cancelAnimationFrame === 'function') {
cancelAnimationFrame(chantState.antBallRaf);
chantState.antBallRaf = null;
}
chantState.antHolding = false;
if (player && typeof player.releaseAntiphonVoices === 'function') {
player.releaseAntiphonVoices(1.1);
}
settleAntiphonVisuals();
resetAntiphonCursor();
syncAntiphonButtons(false);
if (chantState.stepIdx + 1 < chantState.steps.length) {
chantState.stepIdx += 1;
chantState.phase = 'idle';
var nextEl = els.psalmSection.querySelector('[data-od-step="' + chantState.stepIdx + '"]');
scrollLineIntoComfortZone(nextEl);
} else {
chantState.stepIdx = chantState.steps.length;
chantState.phase = 'done';
}
renderChantDock();
}
function getAntiphonBpm() {
var antFactor = state.chantTempo === 'slow' ? 0.88 : (state.chantTempo === 'brisk' ? 1.12 : 1);
return 104 * antFactor;
}
function scheduleAntiphonHoldAudio() {
if (!chantState.antHolding) return;
var player = getPianoPlayer();
var parsed = chantState.antParsed;
if (!player || !parsed || !parsed.notes || !parsed.notes.length) return;
var audioTime = (typeof player.getAudioTime === 'function') ? player.getAudioTime() : 0;
var nowSec = audioTime > 0 ? audioTime : (Date.now() / 1000);
var bpm = getAntiphonBpm();
var beatsPerSec = bpm / 60;
var secPerBeat = 60 / bpm;
var anchorAudio = chantState.antAnchorAudioTime || nowSec;
var anchorBeat = chantState.antAnchorBeat || 0;
var lookaheadSec = 0.080;
var schedHorizonBeat = anchorBeat + ((nowSec + lookaheadSec) - anchorAudio) * beatsPerSec;
var antHost = chantState.antScoreDomId ? document.getElementById(chantState.antScoreDomId) : null;
var antHarms = antHost ? antHost.querySelectorAll('svg g.harm') : [];
if (state.chantChords && Array.isArray(parsed.harmonies)) {
while (chantState.antNextHarmPtr < parsed.harmonies.length) {
var hIdx = chantState.antNextHarmPtr;
var hRec = parsed.harmonies[hIdx];
if (hRec.startBeat > schedHorizonBeat) break;
chantState.antNextHarmPtr += 1;
var nextH = parsed.harmonies[hIdx + 1];
var hEndBeat = nextH ? nextH.startBeat : parsed.totalBeats;
var hDurSec = Math.max(0.42, (hEndBeat - hRec.startBeat) * secPerBeat);
var hStartAt = Math.max(nowSec + 0.002, anchorAudio + (hRec.startBeat - anchorBeat) * secPerBeat);
if (hRec.midiNotes && hRec.midiNotes.length) {
player.scheduleHoldChord(hRec.midiNotes, hStartAt, hDurSec * 0.96, 0.54);
}
if (antHarms[hIdx]) {
(function (hEl, ms) {
hEl.classList.add('od-harm-playing');
chantState.antPendingHarmTimers.push(setTimeout(function () {
hEl.classList.remove('od-harm-playing');
}, ms));
})(antHarms[hIdx], Math.round(hDurSec * 920));
}
}
}
while (chantState.antNextNotePtr < parsed.notes.length) {
var nIdx = chantState.antNextNotePtr;
var n = parsed.notes[nIdx];
if (n.startBeat > schedHorizonBeat) break;
chantState.antNextNotePtr += 1;
var isLastNote = nIdx === parsed.notes.length - 1;
var playDurSec = Math.max(0.20, (n.playDurBeats || n.durBeats || 0.5) * secPerBeat * (isLastNote ? 1.15 : 1.05));
var nStartAt = Math.max(nowSec + 0.002, anchorAudio + (n.startBeat - anchorBeat) * secPerBeat);
if (!n.isTieStop) {
player.scheduleHoldNote(n.midi, nStartAt, playDurSec, 0.84);
}
}
}
function renderAntiphonHoldFrame() {
if (!chantState.antHolding) return;
var player = getPianoPlayer();
var parsed = chantState.antParsed;
if (!player || !parsed || !parsed.notes || !parsed.notes.length) return;
var visTime = (typeof player.getVisualAudioTime === 'function')
? player.getVisualAudioTime()
: ((typeof player.getAudioTime === 'function') ? player.getAudioTime() : (Date.now() / 1000));
var bpm = getAntiphonBpm();
var beatsPerSec = bpm / 60;
var anchorAudio = chantState.antAnchorAudioTime || visTime;
var anchorBeat = chantState.antAnchorBeat || 0;
var visBeat = Math.max(0, anchorBeat + (visTime - anchorAudio) * beatsPerSec);
chantState.antCursorBeat = visBeat;
var k = -1;
for (var i = 0; i < parsed.notes.length; i++) {
if (parsed.notes[i].startBeat <= visBeat + 0.002) k = i;
else break;
}
if (k !== chantState.antLastVisNoteIdx) {
chantState.antLastVisNoteIdx = k;
if (k >= 0 && !parsed.notes[k].isTieStop) pulseOrbNote();
}
var activeSyl = (k >= 0 && parsed.notes[k] && parsed.notes[k].sylIdx >= 0) ? parsed.notes[k].sylIdx : -1;
syncAntiphonKaraokeSyl(activeSyl);
if (chantState.dockAntBallRig) {
positionAntiphonBall(chantState.dockAntBallRig, visBeat, true, k >= 0 ? k : 0);
}
if (chantState.inlineAntBallRig) {
positionAntiphonBall(chantState.inlineAntBallRig, visBeat, true, k >= 0 ? k : 0);
}
updateDiamondProgress(visBeat / Math.max(1, parsed.totalBeats));
if (visBeat >= parsed.totalBeats) {
finishAntiphonAndAdvance();
return;
}
if (chantState.antBallRaf == null && typeof requestAnimationFrame === 'function') {
chantState.antBallRaf = requestAnimationFrame(function () {
chantState.antBallRaf = null;
renderAntiphonHoldFrame();
});
}
}
async function beginAntiphonHold(source) {
if (chantState.antHolding) return;
var player = getPianoPlayer();
if (!player || !state.instrumentMode || !chantState.steps.length) return;
var step = chantState.steps[chantState.stepIdx];
if (!step || step.kind !== 'antiphon') return;
if (chantState.antCueTimer) {
clearTimeout(chantState.antCueTimer);
chantState.antCueTimer = null;
}
if (typeof player.unlockAudio === 'function') player.unlockAudio();
player.stopScore();
var parsed = chantState.antParsed || await ensureChantAntiphonParsed();
if ((source === 'space' && state.chantInputMode === 'hold' && !chantState.spaceHeld) || (source === 'pointer' && chantState.activePointerId == null)) {
return;
}
if (!parsed || !parsed.notes || !parsed.notes.length) {
finishAntiphonAndAdvance();
return;
}
if (typeof player.ensureSamplesReady === 'function') {
await player.ensureSamplesReady(1800);
if ((source === 'space' && state.chantInputMode === 'hold' && !chantState.spaceHeld) || (source === 'pointer' && chantState.activePointerId == null)) {
return;
}
}
if (chantState.antNextNotePtr >= parsed.notes.length) {
finishAntiphonAndAdvance();
return;
}
if (chantState.antNextNotePtr > 0) {
var resumeBeat = parsed.notes[chantState.antNextNotePtr].startBeat;
chantState.antCursorBeat = resumeBeat;
while (chantState.antNextHarmPtr < (parsed.harmonies ? parsed.harmonies.length : 0) &&
parsed.harmonies[chantState.antNextHarmPtr].startBeat < resumeBeat - 0.05) {
chantState.antNextHarmPtr += 1;
}
}
chantState.antHolding = true;
chantState.phase = 'antiphon-playing';
var aNow = (typeof player.getAudioTime === 'function') ? player.getAudioTime() : 0;
var baseSec = aNow > 0 ? aNow : (Date.now() / 1000);
chantState.antLastTickTime = baseSec;
chantState.antAnchorAudioTime = baseSec + 0.020;
chantState.antAnchorBeat = chantState.antCursorBeat || 0;
chantState.antLastVisNoteIdx = -1;
var activeEl = els.psalmSection.querySelector('[data-od-step="' + chantState.stepIdx + '"]');
scrollLineIntoComfortZone(activeEl);
updateHalfLineVisuals();
syncAntiphonButtons(true);
var holdBtn = els.chantDock && els.chantDock.querySelector('[data-od-chant="hold-btn"]');
if (holdBtn) {
holdBtn.classList.add('is-antiphon-playing');
holdBtn.setAttribute('aria-label', getOrbAriaLabel(false, true));
}
triggerChantHaptic(CHANT_HAPTICS.pressIn);
announceLive('Cantando Ant\u00edfona');
if (chantState.antTickInterval) clearInterval(chantState.antTickInterval);
chantState.antTickInterval = setInterval(function () {
if (chantState.antHolding) scheduleAntiphonHoldAudio();
}, 20);
scheduleAntiphonHoldAudio();
renderAntiphonHoldFrame();
}
function stopAntiphonHold(quickDamp) {
var wasHolding = chantState.antHolding;
chantState.antHolding = false;
if (chantState.antTickInterval) {
clearInterval(chantState.antTickInterval);
chantState.antTickInterval = null;
}
if (chantState.antBallRaf != null && typeof cancelAnimationFrame === 'function') {
cancelAnimationFrame(chantState.antBallRaf);
chantState.antBallRaf = null;
}
if (chantState.antParsed && Array.isArray(chantState.antParsed.notes)) {
var parsedAnt = chantState.antParsed;
var rn = 0;
while (rn < parsedAnt.notes.length && parsedAnt.notes[rn].startBeat <= chantState.antCursorBeat + 0.01) {
rn += 1;
}
chantState.antNextNotePtr = rn;
if (Array.isArray(parsedAnt.harmonies)) {
var rh = 0;
while (rh < parsedAnt.harmonies.length && parsedAnt.harmonies[rh].startBeat <= chantState.antCursorBeat + 0.01) {
rh += 1;
}
chantState.antNextHarmPtr = rh;
}
}
if (chantState.phase === 'antiphon-playing') chantState.phase = 'idle';
var holdBtn = els.chantDock && els.chantDock.querySelector('[data-od-chant="hold-btn"]');
if (holdBtn) {
holdBtn.classList.remove('is-antiphon-playing', 'is-note-pulse');
holdBtn.setAttribute('aria-label', getOrbAriaLabel(false, true));
}
settleAntiphonVisuals();
updateHalfLineVisuals();
syncAntiphonButtons(false);
var player = getPianoPlayer();
if (player && typeof player.releaseAntiphonVoices === 'function') {
player.releaseAntiphonVoices(quickDamp ? 0.12 : 1.05);
}
if (chantState.dockAntBallRig) {
positionAntiphonBall(chantState.dockAntBallRig, chantState.antCursorBeat, false, chantState.antNextNotePtr);
}
if (chantState.inlineAntBallRig) {
positionAntiphonBall(chantState.inlineAntBallRig, chantState.antCursorBeat, false, chantState.antNextNotePtr);
}
if (!quickDamp && wasHolding) {
triggerChantHaptic(CHANT_HAPTICS.popOut);
if (chantState.antParsed && chantState.antNextNotePtr >= chantState.antParsed.notes.length) {
if (chantState.antCueTimer) clearTimeout(chantState.antCueTimer);
chantState.antCueTimer = setTimeout(function () {
chantState.antCueTimer = null;
if (!chantState.antHolding) finishAntiphonAndAdvance();
}, 420);
}
}
}
async function beginHoldStep(source) {
if (isAntiphonLocked()) return;
var player = getPianoPlayer();
if (!player || !state.instrumentMode || !chantState.steps.length) return;
if (typeof player.unlockAudio === 'function') player.unlockAudio();
if (chantState.phase === 'done' || chantState.stepIdx >= chantState.steps.length) {
chantState.stepIdx = 0;
chantState.phase = 'idle';
renderChantDock();
} else if (chantState.phase === 'releasing') {
chantState.stepIdx = Math.min(chantState.steps.length - 1, chantState.stepIdx + 1);
chantState.phase = 'idle';
syncChantDockInPlace();
}
var step = chantState.steps[chantState.stepIdx];
if (!step) return;
if (step.kind === 'antiphon') {
beginAntiphonHold(source);
return;
}
var measures = chantState.toneMeasures || await ensureChantToneMeasures();
if ((source === 'space' && state.chantInputMode === 'hold' && !chantState.spaceHeld) || (source === 'pointer' && chantState.activePointerId == null)) {
return;
}
if (!measures || !measures.length) return;
var measureData = measures[step.measureIdx % measures.length];
if (!measureData) return;
chantState.phase = 'holding';
announceLive('Recitando ' + step.verseLabel + ', parte ' + (PART_NUMERALS[step.measureIdx % 4] || (step.measureIdx + 1)));
var toneScoreKey = chantState.toneScoreDomId || 'dock-tone';
clearScoreHighlights(toneScoreKey);
updateHalfLineVisuals();
var activeEl = els.psalmSection.querySelector('.od-half-line[data-od-step="' + chantState.stepIdx + '"]');
scrollLineIntoComfortZone(activeEl);
var holdBtn = els.chantDock && els.chantDock.querySelector('[data-od-chant="hold-btn"]');
if (holdBtn) {
holdBtn.classList.add('is-holding');
holdBtn.classList.remove('is-releasing', 'is-done', 'is-note-pulse');
holdBtn.setAttribute('aria-label', getOrbAriaLabel(false));
}
triggerChantHaptic(CHANT_HAPTICS.pressIn);
startBellowsExhale();
clearLiveChantNotes(true);
player.startChantHold(measureData, {
includeChords: state.chantChords,
onNoteStart: function (nIdx, noteInfo) {
setScoreHighlight(toneScoreKey, 'note', nIdx, true);
showLiveChantNote(nIdx, noteInfo || { midi: measureData.hold.midi, step: measureData.hold.step, alter: measureData.hold.alter, octave: measureData.hold.octave, noteType: measureData.hold.noteType || 'whole', isHold: true });
},
onHarmStart: function (hIdx) { setScoreHighlight(toneScoreKey, 'harm', hIdx, true); }
});
}
function releaseHoldStep() {
if (chantState.phase !== 'holding') return;
var player = getPianoPlayer();
var step = chantState.steps[chantState.stepIdx];
var measures = chantState.toneMeasures;
if (!player || !step || !measures || !measures.length) {
chantState.phase = 'idle';
stopBellowsAnim();
chantState.bellowsAir = 1;
clearLiveChantNotes(true);
renderChantDock();
return;
}
var measureData = measures[step.measureIdx % measures.length];
var releasedIdx = chantState.stepIdx;
var toneScoreKey = chantState.toneScoreDomId || 'dock-tone';
chantState.phase = 'releasing';
clearScoreHighlights(toneScoreKey);
fadeLiveChantNote(null, true);
updateHalfLineVisuals();
var holdBtn = els.chantDock && els.chantDock.querySelector('[data-od-chant="hold-btn"]');
if (holdBtn) {
holdBtn.classList.remove('is-holding', 'is-note-pulse');
holdBtn.classList.add('is-releasing');
holdBtn.setAttribute('aria-label', getOrbAriaLabel(false));
}
var curTempo = CHANT_TEMPOS[state.chantTempo] || CHANT_TEMPOS.normal;
var cadenceMs = player.releaseChantHold(measureData, {
includeChords: state.chantChords,
bpm: curTempo.bpm,
onNoteStart: function (nIdx, noteInfo) {
setScoreHighlight(toneScoreKey, 'note', nIdx, true);
pulseOrbNote();
if (noteInfo) showLiveChantNote(nIdx, noteInfo);
},
onNoteEnd: function (nIdx) {
setScoreHighlight(toneScoreKey, 'note', nIdx, false);
fadeLiveChantNote(nIdx, false);
},
onHarmStart: function (hIdx) { setScoreHighlight(toneScoreKey, 'harm', hIdx, true); },
onHarmEnd: function (hIdx) { setScoreHighlight(toneScoreKey, 'harm', hIdx, false); },
onDone: function () {
if (chantState.phase !== 'releasing' || chantState.stepIdx !== releasedIdx) return;
clearScoreHighlights(toneScoreKey);
clearLiveChantNotes(false);
stopBellowsAnim();
chantState.bellowsAir = 1;
applyBellowsVisuals(1, 1);
if (chantState.stepIdx + 1 < chantState.steps.length) {
chantState.stepIdx += 1;
chantState.phase = 'idle';
var nextEl = els.psalmSection.querySelector('[data-od-step="' + chantState.stepIdx + '"]');
scrollLineIntoComfortZone(nextEl);
syncChantDockInPlace();
} else {
chantState.stepIdx = chantState.steps.length;
chantState.phase = 'done';
renderChantDock();
}
}
});
triggerChantHaptic(CHANT_HAPTICS.popOut);
startBellowsInhale(cadenceMs || 1050);
}
function syncAntiphonButtons(playing) {
var dockBtn = els.chantDock ? els.chantDock.querySelector('[data-od-chant="play-ant"]') : null;
if (dockBtn) {
dockBtn.classList.toggle('is-playing', Boolean(playing));
dockBtn.textContent = playing ? '\u25a0' : '\u266a';
var antLbl = playing ? 'Detener Ant\u00edfona' : 'Escuchar Ant\u00edfona';
dockBtn.setAttribute('title', antLbl);
dockBtn.setAttribute('aria-label', antLbl);
}
var inlineBtns = els.psalmSection ? els.psalmSection.querySelectorAll('.od-ant-inline-play') : [];
for (var i = 0; i < inlineBtns.length; i++) {
inlineBtns[i].classList.toggle('is-playing', Boolean(playing));
inlineBtns[i].textContent = playing ? '\u25a0 Detener' : '\u25b6 Escuchar';
}
}
async function toggleDockAntiphon() {
var player = getPianoPlayer();
var dockBtn = els.chantDock && els.chantDock.querySelector('[data-od-chant="play-ant"]');
var inlineActive = els.psalmSection && els.psalmSection.querySelector('.od-ant-inline-play.is-playing');
var alreadyPlaying = Boolean((dockBtn && dockBtn.classList.contains('is-playing')) || inlineActive);
if (!player || !chantState.antKey) return;
if (typeof player.unlockAudio === 'function') player.unlockAudio();
if (alreadyPlaying) {
stopAntiphonHold(true);
resetAntiphonCursor();
player.stopScore();
syncAntiphonButtons(false);
return;
}
var assets = await getMusicAssets();
var xml = assets.antiphons && assets.antiphons[chantState.antKey];
if (!xml) return;
var parsed = verovioState.parsedScoreCache[chantState.antKey];
if (!parsed) {
parsed = player.parseMusicXmlScore(xml);
verovioState.parsedScoreCache[chantState.antKey] = parsed;
}
stopAntiphonHold(true);
resetAntiphonCursor();
player.stopScore();
chantState.phase = 'idle';
updateHalfLineVisuals();
clearScoreHighlights(chantState.antScoreDomId);
var antHost = chantState.antScoreDomId ? document.getElementById(chantState.antScoreDomId) : null;
var antHarms = antHost ? antHost.querySelectorAll('svg g.harm') : [];
var antFactor = state.chantTempo === 'slow' ? 0.88 : (state.chantTempo === 'brisk' ? 1.12 : 1);
syncAntiphonButtons(true);
player.playScore(parsed, {
includeChords: state.chantChords,
tempoFactor: antFactor,
onStart: function (totalMs, timingInfo) {
if (timingInfo) startAntiphonBallLoop(parsed, timingInfo);
},
onHarmStart: function (i) { if (antHarms[i]) antHarms[i].classList.add('od-harm-playing'); },
onHarmEnd: function (i) { if (antHarms[i]) antHarms[i].classList.remove('od-harm-playing'); },
onStop: function () {
stopAntiphonBallLoop(true);
clearScoreHighlights(chantState.antScoreDomId);
syncAntiphonButtons(false);
}
});
}
function slHeartSvg(filled, cls) {
return '<svg class="' + (cls || 'sl-heart-ico') + (filled ? ' is-filled' : '') + '" viewBox="0 0 24 24" aria-hidden="true" focusable="false">' +
'<path d="M12 21.35l-1.45-1.32C5.4 15.36 2 12.28 2 8.5 2 5.42 4.42 3 7.5 3c1.74 0 3.41.81 4.5 2.09C13.09 3.81 14.76 3 16.5 3 19.58 3 22 5.42 22 8.5c0 3.78-3.4 6.86-8.55 11.54L12 21.35z" ' +
(filled ? 'fill="currentColor" stroke="currentColor" stroke-width="1.2"' : 'fill="none" stroke="currentColor" stroke-width="2"') +
' stroke-linejoin="round"/></svg>';
}
function getFavoritesSet() {
var map = {};
for (var i = 0; i < state.favoritePsalms.length; i++) {
map[state.favoritePsalms[i]] = true;
}
return map;
}
function getTodayPsalmContext(psalmInfo) {
var pInfo = psalmInfo || resolveDailyPsalms(state.date, state.office, state.calendar);
var todaySlugs = {};
var slots = [];
if (pInfo && pInfo.all) {
var defs = [
{ office: 'morning', vespersPick: 0, label: 'Ma\u00f1ana', ref: pInfo.all.m },
{ office: 'evening', vespersPick: 0, label: 'V\u00edsperas I', ref: pInfo.all.v && pInfo.all.v[0] },
{ office: 'evening', vespersPick: 1, label: 'V\u00edsperas II', ref: pInfo.all.v && pInfo.all.v[1] },
{ office: 'night', vespersPick: 0, label: 'Completas', ref: pInfo.all.v && pInfo.all.v[1] }
];
for (var i = 0; i < defs.length; i++) {
if (!defs[i].ref) continue;
var sl = resolvePsalmSlug(defs[i].ref, state.psalterIndex);
if (sl) todaySlugs[sl] = true;
slots.push({
office: defs[i].office,
vespersPick: defs[i].vespersPick,
label: defs[i].label,
ref: defs[i].ref,
slug: sl
});
}
}
return { psalmInfo: pInfo, todaySlugs: todaySlugs, slots: slots };
}
function toggleFavoriteSlug(slug) {
if (!slug) return;
var idx = state.favoritePsalms.indexOf(slug);
if (idx !== -1) {
state.favoritePsalms.splice(idx, 1);
showToast('Quitado de favoritos');
} else {
state.favoritePsalms.push(slug);
showToast('Guardado en favoritos');
}
persistPrefs();
}
function closePsalmPicker() {
if (!state.pickerOpen) return;
state.pickerOpen = false;
if (els.pickerLayer) {
els.pickerLayer.hidden = true;
els.pickerLayer.innerHTML = '';
}
}
function selectPsalmSlug(slug) {
state.selectedPsalmSlug = slug || null;
state.selectedModeOverride = null;
state.forceFullChapter = false;
chantState.stepIdx = 0;
closePsalmPicker();
renderPsalmSection(resolveDailyPsalms(state.date, state.office, state.calendar));
if (root && typeof root.scrollIntoView === 'function') {
try { root.scrollIntoView({ behavior: 'smooth', block: 'start' }); } catch (_) {}
}
}
function stepPsalm(delta) {
var sorted = state.psalterIndex ? sortPsalmSlugs(Object.keys(state.psalterIndex)) : [];
if (!sorted.length) return;
var pInfo = resolveDailyPsalms(state.date, state.office, state.calendar);
var appointedRef = state.office === 'evening' ? pInfo.all.v[state.vespersPick] : pInfo.primary;
var curSlug = state.selectedPsalmSlug || resolvePsalmSlug(appointedRef, state.psalterIndex);
var idx = curSlug ? sorted.indexOf(curSlug) : -1;
var nextIdx = idx === -1 ? (delta > 0 ? 0 : sorted.length - 1) : ((idx + delta + sorted.length) % sorted.length);
selectPsalmSlug(sorted[nextIdx]);
}
function renderPsalmPickerBody() {
if (!els.pickerLayer || !state.pickerOpen || !state.psalterIndex) return;
var bodyEl = els.pickerLayer.querySelector('[data-sl="picker-body"]');
if (!bodyEl) return;
var ctx = getTodayPsalmContext();
var favs = getFavoritesSet();
var pInfo = ctx.psalmInfo;
var appointedRef = state.office === 'evening' ? pInfo.all.v[state.vespersPick] : pInfo.primary;
var activeSlug = state.selectedPsalmSlug || resolvePsalmSlug(appointedRef, state.psalterIndex);
var todayPrimarySlug = resolvePsalmSlug(appointedRef, state.psalterIndex);
var clearBtn = els.pickerLayer.querySelector('[data-sl-act="clear-search"]');
if (clearBtn) clearBtn.hidden = !state.pickerQuery;
var modeStripEl = els.pickerLayer.querySelector('[data-sl="mode-strip"]');
if (modeStripEl) {
if (state.pickerTab === 'modes') {
var modeCounts = {};
Object.keys(state.psalterIndex).forEach(function (sl) {
var m = state.psalterIndex[sl].m;
if (m) modeCounts[m] = (modeCounts[m] || 0) + 1;
});
var mKeys = Object.keys(MODE_LABELS);
var mChips = ['<button type="button" class="sl-mode-chip' + (!state.pickerModeFilter ? ' is-active' : '') + '" data-sl-mode-pick="">Todos los tonos</button>'];
for (var mi = 0; mi < mKeys.length; mi++) {
var mk = mKeys[mi];
var shortLbl = MODE_LABELS[mk].replace('Modo ', 'M');
mChips.push(
'<button type="button" class="sl-mode-chip' + (state.pickerModeFilter === mk ? ' is-active' : '') + '" data-sl-mode-pick="' + escapeHtml(mk) + '">' +
escapeHtml(shortLbl) + ' <span class="sl-mode-cnt">' + (modeCounts[mk] || 0) + '</span>' +
'</button>'
);
}
modeStripEl.hidden = false;
modeStripEl.innerHTML = mChips.join('');
} else {
modeStripEl.hidden = true;
modeStripEl.innerHTML = '';
}
}
if (state.pickerTab === 'today' && !state.pickerQuery.trim()) {
var seasonLabel = (pInfo && pInfo.season && pInfo.season.label) ? pInfo.season.label : 'Tabla p. 340';
var cards = ctx.slots.map(function (slot) {
var meta = slot.slug ? state.psalterIndex[slot.slug] : null;
var isCur = (state.office === slot.office && (slot.office !== 'evening' || state.vespersPick === slot.vespersPick) && !state.selectedPsalmSlug);
var hasAnt = Boolean(meta && meta.a);
var modeTxt = meta && meta.m ? (MODE_LABELS[meta.m] || meta.m) : 'Texto b\u00edblico';
return (
'<button type="button" class="sl-today-card' + (isCur ? ' is-active' : '') + '" data-sl-pick-today="' + escapeHtml(slot.office + '|' + slot.vespersPick) + '">' +
'<span class="sl-today-office">' + escapeHtml(slot.label) + '</span>' +
'<span class="sl-today-ref">Salmo ' + escapeHtml(slot.ref) + (hasAnt ? ' <span class="sl-tile-ant" aria-label="Con ant\u00edfona">\u266a</span>' : '') + '</span>' +
'<span class="sl-today-meta">' + escapeHtml(modeTxt) + (meta && meta.inc ? (' \u00b7 ' + escapeHtml(meta.inc)) : '') + '</span>' +
'</button>'
);
}).join('');
bodyEl.innerHTML =
'<div class="sl-today-head">' + escapeHtml(seasonLabel) + ' \u00b7 Salmos del d\u00eda (Tabla p. 340)</div>' +
'<div class="sl-today-list">' + cards + '</div>';
return;
}
var filtered = filterPsalms(state.psalterIndex, {
tab: state.pickerTab,
modeFilter: state.pickerModeFilter,
query: state.pickerQuery,
favoritesSet: favs,
todaySlugs: ctx.todaySlugs
});
var countEl = els.pickerLayer.querySelector('[data-sl="picker-count"]');
if (countEl) countEl.textContent = filtered.length + ' salmos';
if (!filtered.length) {
var emptyMsg = state.pickerTab === 'favorites' && !state.pickerQuery.trim()
? 'A\u00fan no has guardado salmos favoritos. Toca el coraz\u00f3n en cualquier salmo para guardarlo.'
: 'No se encontraron salmos con ese criterio.';
bodyEl.innerHTML = '<div class="sl-picker-empty">' + escapeHtml(emptyMsg) + '</div>';
return;
}
var qTrim = state.pickerQuery.trim();
var useList = state.pickerView === 'list' || (qTrim && !/^\d+$/.test(qTrim));
if (!useList) {
var tiles = filtered.map(function (slug) {
var meta = state.psalterIndex[slug];
var lbl = getPsalmTileLabel(slug);
var isAct = slug === activeSlug;
var isToday = slug === todayPrimarySlug;
var isFav = Boolean(favs[slug]);
var modeShort = meta.m ? meta.m.replace(/^modo-0?(\d+).*$/, 'M$1') : '';
var cls = 'sl-psalm-tile' + (isAct ? ' is-active' : '') + (isToday ? ' is-today' : '') + (meta.a ? ' has-ant' : '');
return (
'<button type="button" class="' + cls + '" data-sl-pick="' + escapeHtml(slug) + '" title="' + escapeHtml(meta.t + (meta.inc ? ' \u2014 ' + meta.inc : '')) + '">' +
(meta.a ? '<span class="sl-tile-badge sl-tile-ant" aria-hidden="true">\u266a</span>' : '') +
(isFav ? '<span class="sl-tile-badge sl-tile-fav" aria-hidden="true">' + slHeartSvg(true) + '</span>' : '') +
'<span class="sl-tile-num">' + escapeHtml(lbl.main) + (lbl.sub ? '<span class="sl-tile-sub">:' + escapeHtml(lbl.sub) + '</span>' : '') + '</span>' +
'<span class="sl-tile-mode">' + escapeHtml(modeShort) + '</span>' +
'</button>'
);
}).join('');
bodyEl.innerHTML = '<div class="sl-psalm-grid">' + tiles + '</div>';
} else {
var rows = filtered.map(function (slug) {
var meta = state.psalterIndex[slug];
var lbl = getPsalmTileLabel(slug);
var isAct = slug === activeSlug;
var isToday = slug === todayPrimarySlug;
var isFav = Boolean(favs[slug]);
var modeTxt = meta.m ? (MODE_LABELS[meta.m] || meta.m) : '';
return (
'<div class="sl-psalm-row' + (isAct ? ' is-active' : '') + (isToday ? ' is-today' : '') + '">' +
'<button type="button" class="sl-row-main" data-sl-pick="' + escapeHtml(slug) + '">' +
'<span class="sl-row-num">' + escapeHtml(lbl.main) + (lbl.sub ? '<small>:' + escapeHtml(lbl.sub) + '</small>' : '') + '</span>' +
'<span class="sl-row-body">' +
'<span class="sl-row-top">' +
'<span class="sl-row-title">' + escapeHtml(meta.t) + '</span>' +
(meta.a ? '<span class="sl-row-tag is-ant">\u266a Ant\u00edfona</span>' : '') +
(modeTxt ? '<span class="sl-row-tag">' + escapeHtml(modeTxt) + '</span>' : '') +
'</span>' +
(meta.inc ? '<span class="sl-row-inc">' + escapeHtml(meta.inc) + '</span>' : '') +
'</span>' +
'</button>' +
'<button type="button" class="sl-row-fav' + (isFav ? ' is-fav' : '') + '" data-sl-fav="' + escapeHtml(slug) + '" aria-pressed="' + (isFav ? 'true' : 'false') + '" aria-label="' + (isFav ? 'Quitar de favoritos' : 'Guardar en favoritos') + '">' + slHeartSvg(isFav) + '</button>' +
'</div>'
);
}).join('');
bodyEl.innerHTML = '<div class="sl-psalm-list">' + rows + '</div>';
}
}
function renderPsalmPicker() {
if (!els.pickerLayer) return;
if (!state.pickerOpen) {
els.pickerLayer.hidden = true;
els.pickerLayer.innerHTML = '';
return;
}
var allCount = state.psalterIndex ? Object.keys(state.psalterIndex).length : 0;
var antCount = 0;
if (state.psalterIndex) {
Object.keys(state.psalterIndex).forEach(function (sl) { if (state.psalterIndex[sl].a) antCount++; });
}
var favCount = state.favoritePsalms.length;
var tabs = [
{ id: 'all', label: 'Todos (' + allCount + ')' },
{ id: 'today', label: 'Hoy' },
{ id: 'antiphon', label: '\u266a Ant\u00edfona (' + antCount + ')' },
{ id: 'classics', label: 'Cl\u00e1sicos' },
{ id: 'modes', label: 'Por Tono' },
{ id: 'favorites', label: 'Favoritos' + (favCount ? ' (' + favCount + ')' : ''), icon: slHeartSvg(state.pickerTab === 'favorites') }
];
var tabsHtml = tabs.map(function (tb) {
return '<button type="button" class="sl-picker-tab' + (state.pickerTab === tb.id ? ' is-active' : '') + '" data-sl-picker-tab="' + tb.id + '">' + (tb.icon || '') + escapeHtml(tb.label) + '</button>';
}).join('');
els.pickerLayer.hidden = false;
els.pickerLayer.innerHTML =
'<div class="sl-picker-backdrop" data-sl-act="close-picker"></div>' +
'<div class="sl-picker-sheet" role="dialog" aria-modal="true" aria-label="Explorar el Salterio">' +
buildPsalterCornersMarkup() +
'<div class="sl-picker-head">' +
'<div class="sl-picker-title-col">' +
'<span class="sl-picker-title">Salterio \u00b7 Cantata</span>' +
'<span class="sl-picker-count" data-sl="picker-count">' + allCount + ' salmos</span>' +
'</div>' +
'<div class="sl-picker-head-actions">' +
'<div class="sl-view-toggle" role="group" aria-label="Vista del Salterio">' +
'<button type="button" class="sl-view-btn' + (state.pickerView === 'grid' ? ' is-active' : '') + '" data-sl-view="grid" title="Vista en cuadr\u00edcula" aria-label="Cuadr\u00edcula">\u229e</button>' +
'<button type="button" class="sl-view-btn' + (state.pickerView === 'list' ? ' is-active' : '') + '" data-sl-view="list" title="Vista en lista" aria-label="Lista">\u2261</button>' +
'</div>' +
'<button type="button" class="od-icon-btn sl-picker-close" data-sl-act="close-picker" aria-label="Cerrar selector">\u00d7</button>' +
'</div>' +
'</div>' +
'<div class="sl-picker-search-wrap">' +
'<span class="sl-search-ico" aria-hidden="true">\u2315</span>' +
'<input type="search" class="sl-picker-search" data-od="picker-search" value="' + escapeHtml(state.pickerQuery) + '" placeholder="Buscar por n\u00famero, verso o ant\u00edfona\u2026" autocomplete="off" spellcheck="false">' +
'<button type="button" class="sl-search-clear" data-sl-act="clear-search" aria-label="Limpiar b\u00fasqueda"' + (state.pickerQuery ? '' : ' hidden') + '>\u00d7</button>' +
'</div>' +
'<div class="sl-picker-tabs">' + tabsHtml + '</div>' +
'<div class="sl-mode-strip" data-sl="mode-strip" hidden></div>' +
'<div class="sl-picker-body" data-sl="picker-body"></div>' +
'</div>';
renderPsalmPickerBody();
}
async function renderPsalmSection(psalmInfo) {
var isPsalmOpen = Boolean(state.psalmOpen);
els.psalmSection.classList.toggle('is-open', isPsalmOpen);
var activePlayer = getPianoPlayer();
if (activePlayer) activePlayer.stopScore();
stopAntiphonHold(true);
resetAntiphonCursor();
stopAntiphonBallLoop(false);
var tr = TRANSLATIONS[state.translation] || TRANSLATIONS.RVR60;
var appointedRef = state.office === 'evening' ? psalmInfo.all.v[state.vespersPick] : psalmInfo.primary;
var appointedDisplay = 'Salmo ' + appointedRef;
var resolvedSlug = state.selectedPsalmSlug || resolvePsalmSlug(appointedRef, state.psalterIndex);
var psalmDoc = resolvedSlug ? await getPsalmDoc(resolvedSlug).catch(function () { return null; }) : null;
var isCustomPick = Boolean(state.selectedPsalmSlug);
var useSalterio = Boolean(psalmDoc && !state.forceFullChapter);
var coverage = useSalterio ? psalmCoversRequestedRange(psalmDoc, isCustomPick ? '' : appointedRef) : { coversAll: false };
var defaultMode = useSalterio ? (psalmDoc.m || null) : null;
var activeMode = useSalterio ? (state.selectedModeOverride || defaultMode) : null;
var hasAntiphon = Boolean(psalmDoc && psalmDoc.a);
var hasMusic = Boolean(psalmDoc && (activeMode || hasAntiphon));
var headingText = psalmDoc
? (isCustomPick ? psalmDoc.t : appointedDisplay)
: appointedDisplay;
var modeLabel = activeMode ? (MODE_LABELS[activeMode] || activeMode) : '';
var modeBadge = activeMode ? (modeLabel + (state.selectedModeOverride ? ' \u00b7 personalizado' : '')) : ('Texto ' + tr.short);
var activeIndexMeta = (resolvedSlug && state.psalterIndex && state.psalterIndex[resolvedSlug]) ? state.psalterIndex[resolvedSlug] : null;
var triggerLabel = resolvedSlug ? getPsalmTileLabel(resolvedSlug) : { main: (appointedRef.split(':')[0] || '\u00b7'), sub: '' };
var triggerIncipit = (activeIndexMeta && activeIndexMeta.inc) || extractPsalmIncipit(psalmDoc) || (psalmDoc ? '' : 'Cargar cap\u00edtulo b\u00edblico');
var isFav = Boolean(resolvedSlug && state.favoritePsalms.indexOf(resolvedSlug) !== -1);
var modeKeys = Object.keys(MODE_LABELS);
var toneOptions = ['<option value="">' + (defaultMode ? ('Tono asignado: ' + escapeHtml(MODE_LABELS[defaultMode] || defaultMode)) : 'Elegir tono') + '</option>'];
for (var mi = 0; mi < modeKeys.length; mi++) {
var mk = modeKeys[mi];
var mSel = state.selectedModeOverride === mk ? ' selected' : '';
toneOptions.push('<option value="' + escapeHtml(mk) + '"' + mSel + '>' + escapeHtml(MODE_LABELS[mk]) + '</option>');
}
var toneSelectHtml = (useSalterio && activeMode)
? '<select class="od-psalm-select od-tone-select" data-od="tone-select" aria-label="Cambiar tono del Salmo">' + toneOptions.join('') + '</select>'
: '';
var vespersToggle = '';
if (!isCustomPick && state.office === 'evening') {
vespersToggle =
'<button type="button" class="od-pill-btn' + (state.vespersPick === 0 ? ' is-active' : '') + '" data-od-vespers="0">Salmo ' + escapeHtml(psalmInfo.all.v[0]) + '</button>' +
'<button type="button" class="od-pill-btn' + (state.vespersPick === 1 ? ' is-active' : '') + '" data-od-vespers="1">Salmo ' + escapeHtml(psalmInfo.all.v[1]) + '</button>';
}
var selectorRowHtml =
'<div class="sl-selector-row">' +
'<button type="button" class="od-icon-btn sl-step-btn" data-od-act="prev-psalm" title="Salmo anterior" aria-label="Salmo anterior">\u2039</button>' +
'<button type="button" class="sl-picker-trigger" data-od-act="open-picker" aria-haspopup="dialog" aria-expanded="' + (state.pickerOpen ? 'true' : 'false') + '">' +
'<span class="sl-trigger-num">' + escapeHtml(triggerLabel.main) + (triggerLabel.sub ? '<small>:' + escapeHtml(triggerLabel.sub) + '</small>' : '') + '</span>' +
'<span class="sl-trigger-body">' +
'<span class="sl-trigger-title-row">' +
'<span class="sl-trigger-title">' + escapeHtml(headingText) + '</span>' +
(hasAntiphon ? '<span class="sl-trigger-ant-badge">\u266a Ant\u00edfona</span>' : '') +
'</span>' +
(triggerIncipit ? '<span class="sl-trigger-incipit">' + escapeHtml(triggerIncipit) + '</span>' : '') +
'</span>' +
'<span class="sl-trigger-caret">Salterio \u25be</span>' +
'</button>' +
'<button type="button" class="od-icon-btn sl-step-btn" data-od-act="next-psalm" title="Siguiente Salmo" aria-label="Siguiente Salmo">\u203a</button>' +
(resolvedSlug ? '<button type="button" class="od-icon-btn sl-fav-btn' + (isFav ? ' is-fav' : '') + '" data-od-act="toggle-fav-current" aria-pressed="' + (isFav ? 'true' : 'false') + '" title="' + (isFav ? 'Quitar de favoritos' : 'Guardar en favoritos') + '" aria-label="' + (isFav ? 'Quitar de favoritos' : 'Guardar en favoritos') + '">' + slHeartSvg(isFav) + '</button>' : '') +
'</div>';
var toolbarHtml =
'<div class="od-psalm-toolbar">' +
selectorRowHtml +
'<div class="od-psalm-chips">' +
(isCustomPick ? '<button type="button" class="od-pill-btn sl-back-today-btn" data-od-act="psalm-back-today">\u21a9 ' + escapeHtml(appointedDisplay) + '</button>' : '') +
vespersToggle +
toneSelectHtml +
(activeMode && useSalterio ? '<button type="button" class="od-pill-btn od-psalm-inst-cta' + (state.instrumentMode ? ' is-active' : '') + '" data-od-act="toggle-inst-mode">Modo Instrumento</button>' : '') +
(hasMusic ? '<button type="button" class="od-pill-btn' + (state.showMusic ? ' is-active' : '') + '" data-od-act="toggle-music">\u266a Partitura</button>' : '') +
(psalmDoc && !state.forceFullChapter ? '<button type="button" class="od-pill-btn' + (state.showPointing ? ' is-active' : '') + '" data-od-act="toggle-pointing">| Puntuaci\u00f3n</button>' : '') +
(hasAntiphon ? '<button type="button" class="od-pill-btn' + (state.showAntiphon ? ' is-active' : '') + '" data-od-act="toggle-antiphon">Ant\u00edfona</button>' : '') +
'</div>' +
'</div>';
var kickerText = isCustomPick ? 'Salterio \u00b7 Cantata' : 'Salmo del d\u00eda';
var seasonObj = psalmInfo.season || resolveDailySeason(state.date);
var officeBarHtml = '<div class="sl-office-strip">' +
  '<span class="sl-season-label">' + escapeHtml(seasonObj.label || '') + '</span>' +
  '<div class="sl-office-btns" role="group" aria-label="Oficio diario">' +
    '<button type="button" class="od-pill-btn' + (state.office === 'morning' ? ' is-active' : '') + '" data-sl-office="morning">Matutina</button>' +
    '<button type="button" class="od-pill-btn' + (state.office === 'midday' ? ' is-active' : '') + '" data-sl-office="midday">Mediod\u00eda</button>' +
    '<button type="button" class="od-pill-btn' + (state.office === 'evening' ? ' is-active' : '') + '" data-sl-office="evening">V\u00edsperas</button>' +
    '<button type="button" class="od-pill-btn' + (state.office === 'night' ? ' is-active' : '') + '" data-sl-office="night">Completas</button>' +
  '</div>' +
'</div>';
var headerHtml =
officeBarHtml +
'<div class="od-psalm-top">' +
'<div class="od-fold-title-col">' +
'<span class="od-fold-kicker">' + escapeHtml(kickerText) + '</span>' +
'<h3 class="od-psalm-heading">' + escapeHtml(headingText) + '</h3>' +
'<span class="od-psalm-meta">Tabla p. 340 \u00b7 ' + escapeHtml(modeBadge) + '</span>' +
'</div>' +
'</div>';
var toolbarBlock =
'<div class="od-psalm-header">' +
toolbarHtml +
'</div>';
var bodyParts = [];
var scoreSlots = [];
chantState.steps = [];
chantState.phase = 'idle';
chantState.activePointerId = null;
stopAntiphonProgress();
chantState.antParsed = null;
chantState.toneMeasures = null;
chantState.modeKey = activeMode;
if (chantState.toneSvgModeKey !== activeMode) {
chantState.toneSvgHtml = '';
chantState.toneSvgModeKey = null;
}
if (useSalterio && chantState.modeKey && activePlayer && typeof activePlayer.parsePsalmToneMeasures === 'function' && state.tonesXml && state.tonesXml[chantState.modeKey]) {
chantState.toneMeasures = activePlayer.parsePsalmToneMeasures(state.tonesXml[chantState.modeKey]);
}
chantState.antKey = (useSalterio && hasAntiphon) ? resolvedSlug : null;
chantState.antText = (useSalterio && hasAntiphon) ? psalmDoc.a : '';
chantState.toneScoreDomId = null;
chantState.antScoreDomId = null;
if (useSalterio) {
function pushAntiphonStep() {
var sIdx = chantState.steps.length;
chantState.steps.push({
stepIdx: sIdx,
verseLabel: 'Ant\u00edfona',
measureIdx: -1,
kind: 'antiphon',
holdHtml: escapeHtml(psalmDoc.a),
releaseHtml: ''
});
return sIdx;
}
var useAnt = hasAntiphon && state.showAntiphon;
var hasAntMusic = Boolean(useAnt && ((state.antiphonsXml && state.antiphonsXml[resolvedSlug]) || psalmDoc.a));
if (useAnt) {
var openAntStepIdx = pushAntiphonStep();
if (state.showMusic) {
var antDomId = 'od-score-ant-' + Date.now();
chantState.antScoreDomId = antDomId;
scoreSlots.push({ domId: antDomId, kind: 'antiphon', key: resolvedSlug });
bodyParts.push(
'<div class="od-antiphon-block is-score-open" data-od-step="' + openAntStepIdx + '">' +
'<div class="od-antiphon-head"><div class="od-antiphon-label">Ant\u00edfona</div></div>' +
'<div class="od-score-wrap od-ant-score-wrap">' +
'<div id="' + antDomId + '"><div class="od-score-loading">Cargando partitura de la ant\u00edfona...</div></div>' +
'</div>' +
'<div class="od-antiphon-text is-subtext">' + escapeHtml(psalmDoc.a) + '</div>' +
'</div>'
);
} else {
bodyParts.push(
'<div class="od-antiphon-block" data-od-step="' + openAntStepIdx + '">' +
'<div class="od-antiphon-head">' +
'<div class="od-antiphon-label">Ant\u00edfona</div>' +
'<button type="button" class="od-ant-inline-play" data-od-act="play-antiphon-inline">\u25b6 Escuchar</button>' +
'</div>' +
'<div class="od-antiphon-text">' +
(hasAntMusic ? '<span class="od-sung-note" aria-label="Cantado">\u266a</span>' : '') +
escapeHtml(psalmDoc.a) +
'</div>' +
'</div>'
);
}
}
if (state.showMusic && activeMode) {
var toneDomId = 'od-score-tone-' + Date.now();
chantState.toneScoreDomId = toneDomId;
scoreSlots.push({ domId: toneDomId, kind: 'tone', key: activeMode });
bodyParts.push(
'<div class="od-score-wrap">' +
'<div class="od-score-label">Tono del Salmo \u00b7 ' + escapeHtml(MODE_LABELS[activeMode] || activeMode) + '</div>' +
'<div id="' + toneDomId + '"><div class="od-score-loading">Cargando partitura del tono...</div></div>' +
'</div>'
);
}
var allowedSet = (!isCustomPick && coverage.coversAll) ? parseVerseSet(appointedRef) : null;
var numMeasures = (activeMode === 'modo-09-am' || activeMode === 'modo-10-e') ? 4 : 2;
var toneCursor = 0;
var versesHtml = [];
var lastKeptWasSkipped = false;
var blocks = psalmDoc.b || [];
function buildSegmentedLines(rawText, verseLabel, kind) {
var lines = String(rawText || '').split('\n').filter(function (ln) { return ln.trim().length > 0; });
var lineHtmls = [];
for (var li = 0; li < lines.length; li++) {
var segs = splitPointedHalfVerse(lines[li], state.showPointing);
var stepIdx = chantState.steps.length;
var measureIdx = toneCursor;
var isPartB = (li % 2 === 1);
toneCursor = (toneCursor + 1) % numMeasures;
chantState.steps.push({
stepIdx: stepIdx,
verseLabel: verseLabel,
measureIdx: measureIdx,
kind: kind,
holdHtml: segs.holdHtml,
releaseHtml: segs.releaseHtml
});
lineHtmls.push(
'<span class="od-half-line' + (isPartB ? ' is-part-b' : '') + '" data-od-step="' + stepIdx + '" data-od-measure="' + measureIdx + '">' +
'<span class="od-part-tag" aria-hidden="true">' + PART_NUMERALS[measureIdx % 4] + '</span>' +
'<span class="od-seg-hold">' + segs.holdHtml + '</span>' +
'<span class="od-seg-release">' + segs.releaseHtml + '</span>' +
'</span>'
);
}
return lineHtmls.join('');
}
for (var bi = 0; bi < blocks.length; bi++) {
var blk = blocks[bi];
if (blk[0] === 'a') {
if (!useAnt || lastKeptWasSkipped) continue;
toneCursor = 0;
var midAntStepIdx = pushAntiphonStep();
versesHtml.push(
'<div class="od-antiphon-block" data-od-step="' + midAntStepIdx + '">' +
'<div class="od-antiphon-head">' +
'<div class="od-antiphon-label">Ant\u00edfona</div>' +
'<button type="button" class="od-ant-inline-play" data-od-act="play-antiphon-inline">\u25b6 Escuchar</button>' +
'</div>' +
'<div class="od-antiphon-text">' + escapeHtml(psalmDoc.a) + '</div>' +
'</div>'
);
continue;
}
var vNum = blk[0];
var vText = blk[1];
if (allowedSet && vNum != null && !allowedSet[vNum]) {
lastKeptWasSkipped = true;
continue;
}
lastKeptWasSkipped = false;
var vLabel = vNum != null ? ('Vers\u00edculo ' + vNum) : 'Vers\u00edculo';
versesHtml.push(
'<div class="od-psalm-verse">' +
'<span class="od-psalm-vnum">' + (vNum != null ? escapeHtml(vNum) : '') + '</span>' +
'<div class="od-psalm-vtext">' + buildSegmentedLines(vText, vLabel, 'verse') + '</div>' +
'</div>'
);
}
bodyParts.push('<div class="od-psalm-verses">' + versesHtml.join('') + '</div>');
if (useAnt) {
var closeAntStepIdx = pushAntiphonStep();
bodyParts.push(
'<div class="od-antiphon-block" data-od-step="' + closeAntStepIdx + '">' +
'<div class="od-antiphon-head">' +
'<div class="od-antiphon-label">Ant\u00edfona</div>' +
'<button type="button" class="od-ant-inline-play" data-od-act="play-antiphon-inline">\u25b6 Escuchar</button>' +
'</div>' +
'<div class="od-antiphon-text">' + escapeHtml(psalmDoc.a) + '</div>' +
'</div>'
);
}
toneCursor = 0;
bodyParts.push(
'<div class="od-psalm-gloria">' +
'<span class="od-psalm-gloria-icon">' + doxologySvg() + '</span>' +
'<div>' + buildSegmentedLines(GLORIA_PATRI_POINTED, 'Gloria Patri', 'gloria') + '</div>' +
'</div>'
);
if (chantState.stepIdx >= chantState.steps.length) chantState.stepIdx = 0;
if (!isCustomPick && !coverage.coversAll) {
bodyParts.push(
'<div class="od-psalm-note">' +
'<span>Salterio puntuado (vv. ' + coverage.minV + '\u2013' + coverage.maxV + ').</span>' +
'<button type="button" class="od-pill-btn" data-od-act="psalm-full-api">Cargar cap\u00edtulo completo (' + escapeHtml(tr.short) + ')</button>' +
'</div>'
);
}
} else {
var apiTargetRef = isCustomPick && psalmDoc ? psalmDoc.t : appointedDisplay;
var psalmBodyId = 'od-psalm-api-' + Date.now();
bodyParts.push(
'<div id="' + psalmBodyId + '" class="od-reading-body">' +
'<div class="od-skeleton"><div class="od-skel-line w-95"></div><div class="od-skel-line w-85"></div><div class="od-skel-line w-65"></div></div>' +
'</div>' +
'<div class="od-psalm-gloria">' +
'<span class="od-psalm-gloria-icon">' + doxologySvg() + '</span>' +
'<div>' + formatPointed(GLORIA_PATRI_POINTED, state.showPointing) + '</div>' +
'</div>' +
(psalmDoc && state.forceFullChapter
? '<div class="od-psalm-note"><button type="button" class="od-pill-btn" data-od-act="psalm-salterio-back">Volver al Salterio puntuado</button></div>'
: '<div class="od-psalm-note">Este Salmo no est\u00e1 en el Salterio puntuado; texto cargado en ' + escapeHtml(tr.short) + '.</div>')
);
els.psalmSection.innerHTML = headerHtml + '<div class="od-psalm-body">' + toolbarBlock + bodyParts.join('') + '</div>';
if (!isSalterioTabVisible()) { state._needsVisibleScoreMount = true; } else { state._needsVisibleScoreMount = false; }
renderChantDock();
if (isPsalmOpen) {
fetchPassageHtml(apiTargetRef, state.translation, proxyUrl, apiKey)
.then(function (html) {
var box = document.getElementById(psalmBodyId);
if (box) box.innerHTML = html;
})
.catch(function () {
var box = document.getElementById(psalmBodyId);
if (box) {
var bgUrl = 'https://www.biblegateway.com/passage/?search=' + encodeURIComponent(apiTargetRef) + '&version=' + encodeURIComponent(tr.bgCode);
box.innerHTML =
'<div class="od-error-box">' +
'<span>No se pudo cargar ' + escapeHtml(apiTargetRef) + '.</span>' +
'<span><button type="button" class="od-pill-btn" data-od-act="retry-psalm">Reintentar</button> ' +
'<a class="od-ext-link" href="' + bgUrl + '" target="_blank" rel="noopener">BibleGateway \u2197</a></span>' +
'</div>';
}
});
}
return;
}
els.psalmSection.innerHTML = headerHtml + '<div class="od-psalm-body">' + toolbarBlock + bodyParts.join('') + '</div>';
chantState.psalmInView = checkPsalmInViewport();
renderChantDock();
if (isPsalmOpen && state.instrumentMode && chantState.modeKey) ensureChantToneMeasures().catch(function () {});
if (isPsalmOpen && scoreSlots.length) mountScores(scoreSlots);
}
async function renderAll() {
if (!state.calendar) return;
var psalmInfo = resolveDailyPsalms(state.date, state.office, state.calendar);
await renderPsalmSection(psalmInfo);
}
var pianoWarmed = false;
function warmupPianoOnce() {
var p = getPianoPlayer();
if (!p) return;
if (typeof p.unlockAudio === 'function') {
var ctx = p.unlockAudio();
if (ctx && ctx.state === 'running') pianoWarmed = true;
} else if (!pianoWarmed && typeof p.warmupSamples === 'function') {
pianoWarmed = true;
p.warmupSamples();
}
}
root.addEventListener('touchstart', function (ev) {
if (!pianoWarmed) warmupPianoOnce();
var holdBtn = ev.target && ev.target.closest('[data-od-chant="hold-btn"]');
if (holdBtn) {
warmupPianoOnce();
ev.preventDefault();
}
}, { passive: false });
root.addEventListener('contextmenu', function (ev) {
if (ev.target && ev.target.closest('.od-chant-dock')) {
ev.preventDefault();
}
});
root.addEventListener('dragstart', function (ev) {
if (ev.target && ev.target.closest('.od-chant-dock')) {
ev.preventDefault();
}
});
root.addEventListener('pointerdown', function (ev) {
warmupPianoOnce();
var holdBtn = ev.target && ev.target.closest('[data-od-chant="hold-btn"]');
if (holdBtn) {
if (isAntiphonLocked()) {
ev.preventDefault();
return;
}
var curPtrStep = chantState.steps[chantState.stepIdx];
if (curPtrStep && curPtrStep.kind === 'antiphon' && chantState.phase !== 'done') {
if (state.chantInputMode === 'tap') {
ev.preventDefault();
chantState.lastPtrHandledTs = Date.now();
if (chantState.antHolding) stopAntiphonHold(false);
else beginAntiphonHold('tap');
return;
}
ev.preventDefault();
if (document.activeElement && document.activeElement.tagName && document.activeElement.tagName.toUpperCase() === 'BUTTON') {
try { document.activeElement.blur(); } catch (_) {}
}
if (chantState.activePointerId != null) return;
chantState.activePointerId = ev.pointerId != null ? ev.pointerId : 'mouse';
try {
if (holdBtn.setPointerCapture && ev.pointerId != null) holdBtn.setPointerCapture(ev.pointerId);
} catch (_) {}
beginAntiphonHold('pointer');
return;
}
if (state.chantInputMode === 'tap') {
ev.preventDefault();
chantState.lastPtrHandledTs = Date.now();
if (chantState.phase === 'holding') releaseHoldStep();
else beginHoldStep('tap');
return;
}
ev.preventDefault();
if (document.activeElement && document.activeElement.tagName && document.activeElement.tagName.toUpperCase() === 'BUTTON') {
try { document.activeElement.blur(); } catch (_) {}
}
if (chantState.activePointerId != null) return;
chantState.activePointerId = ev.pointerId != null ? ev.pointerId : 'mouse';
try {
if (holdBtn.setPointerCapture && ev.pointerId != null) holdBtn.setPointerCapture(ev.pointerId);
} catch (_) {}
beginHoldStep('pointer');
}
});
function handlePointerFinish(ev) {
if (chantState.activePointerId == null) return;
if (ev.pointerId != null && chantState.activePointerId !== 'mouse' && ev.pointerId !== chantState.activePointerId) return;
chantState.activePointerId = null;
if (chantState.antHolding) {
stopAntiphonHold(false);
} else {
releaseHoldStep();
}
}
root.addEventListener('touchend', function () {
warmupPianoOnce();
}, { passive: true });
function handleSlTouchEndSafety(ev) {
if (ev && ev.touches && ev.touches.length > 0) return;
if (chantState.activePointerId != null && chantState.activePointerId !== 'mouse') {
chantState.activePointerId = null;
if (chantState.antHolding) stopAntiphonHold(false);
else releaseHoldStep();
}
}
window.addEventListener('pointerup', handlePointerFinish);
window.addEventListener('pointercancel', handlePointerFinish);
window.addEventListener('touchend', handleSlTouchEndSafety, { passive: true });
window.addEventListener('touchcancel', handleSlTouchEndSafety, { passive: true });
function releaseSlActiveHolds() {
chantState.spaceHeld = false;
if (chantState.antHolding) {
chantState.activePointerId = null;
stopAntiphonHold(false);
} else if (chantState.phase === 'holding') {
chantState.activePointerId = null;
releaseHoldStep();
}
}
window.addEventListener('blur', releaseSlActiveHolds);
function isTextInputTarget(el) {
if (!el) return false;
if (el.isContentEditable) return true;
var tag = el.tagName ? el.tagName.toUpperCase() : '';
return tag === 'INPUT' || tag === 'SELECT' || tag === 'TEXTAREA';
}
window.addEventListener('keydown', function (ev) {
if (!isSalterioTabVisible()) return;
if (!isTextInputTarget(ev.target)) warmupPianoOnce();
if (ev.key === 'Escape' && state.pickerOpen) {
ev.preventDefault();
closePsalmPicker();
return;
}
var isSpace = ev.code === 'Space' || ev.key === ' ';
if (!isSpace) return;
if (ev.ctrlKey || ev.metaKey || ev.altKey) return;
if (state.pickerOpen) return;
if (!state.psalmOpen || !state.instrumentMode || !chantState.psalmInView || !chantState.steps.length) return;
if (isTextInputTarget(ev.target)) return;
ev.preventDefault();
if (document.activeElement && document.activeElement.tagName && document.activeElement.tagName.toUpperCase() === 'BUTTON') {
try { document.activeElement.blur(); } catch (_) {}
}
if (ev.repeat || chantState.spaceHeld) return;
chantState.spaceHeld = true;
if (isAntiphonLocked()) return;
var curSpaceStep = chantState.steps[chantState.stepIdx];
if (curSpaceStep && curSpaceStep.kind === 'antiphon' && chantState.phase !== 'done') {
if (state.chantInputMode === 'tap') {
if (chantState.antHolding) stopAntiphonHold(false);
else beginAntiphonHold('tap');
} else {
beginAntiphonHold('space');
}
return;
}
if (state.chantInputMode === 'tap') {
if (chantState.phase === 'holding') releaseHoldStep();
else beginHoldStep('tap');
} else {
beginHoldStep('space');
}
}, true);
window.addEventListener('keyup', function (ev) {
if (!isSalterioTabVisible()) return;
var isSpace = ev.code === 'Space' || ev.key === ' ';
if (!isSpace) return;
var wasSpaceHeld = chantState.spaceHeld;
chantState.spaceHeld = false;
if (state.psalmOpen && state.instrumentMode && chantState.psalmInView && chantState.steps.length && !isTextInputTarget(ev.target)) {
ev.preventDefault();
}
if (state.chantInputMode !== 'tap' && wasSpaceHeld) {
if (chantState.antHolding) stopAntiphonHold(false);
else if (chantState.phase === 'holding') releaseHoldStep();
}
}, true);
function isAnyScorePlaying() {
var p = getPianoPlayer();
if (p && typeof p.isPlaying === 'function' && p.isPlaying()) return true;
return chantState.antHolding || chantState.phase === 'holding' || chantState.phase === 'releasing';
}
if (typeof document !== 'undefined' && document.addEventListener) {
document.addEventListener('visibilitychange', function () {
if (document.hidden) {
pianoWarmed = false;
releaseSlActiveHolds();
var p = getPianoPlayer();
if (p && typeof p.stopScore === 'function') p.stopScore();
}
syncWakeLock();
});
}
root.addEventListener('click', function (ev) {
warmupPianoOnce();
var target = ev.target;
var stepTargetEl = target.closest('[data-od-step]');
if (stepTargetEl && state.instrumentMode) {
if (isAntiphonLocked()) return;
var player = getPianoPlayer();
if (player) player.stopScore();
stopAntiphonHold(true);
resetAntiphonCursor();
clearScoreHighlights(chantState.toneScoreDomId);
chantState.stepIdx = Number(stepTargetEl.getAttribute('data-od-step')) || 0;
chantState.phase = 'idle';
chantState.dockMinimized = false;
renderChantDock();
setTimeout(function () { scrollLineIntoComfortZone(stepTargetEl, false); }, 50);
return;
}
var chantActBtn = target.closest('[data-od-chant]');
if (chantActBtn) {
var cAct = chantActBtn.getAttribute('data-od-chant');
var player = getPianoPlayer();
if (cAct === 'hold-btn') {
if (Date.now() - (chantState.lastPtrHandledTs || 0) < 450) return;
if (isAntiphonLocked()) return;
var curClkStep = chantState.steps[chantState.stepIdx];
if (curClkStep && curClkStep.kind === 'antiphon' && chantState.phase !== 'done') {
if (state.chantInputMode === 'tap') {
if (chantState.antHolding) stopAntiphonHold(false);
else beginAntiphonHold('tap');
}
return;
}
if (state.chantInputMode === 'tap') {
if (chantState.phase === 'holding') releaseHoldStep();
else beginHoldStep('tap');
}
return;
}
if (cAct === 'toggle-input') {
if (isAntiphonLocked()) return;
if (player) player.stopScore();
stopAntiphonHold(true);
clearScoreHighlights(chantState.toneScoreDomId || 'dock-tone');
stopBellowsAnim();
chantState.bellowsAir = 1;
chantState.phase = 'idle';
chantState.activePointerId = null;
state.chantInputMode = (state.chantInputMode === 'tap') ? 'hold' : 'tap';
persistPrefs();
renderChantDock();
return;
}
if (cAct === 'toggle-opts') {
chantState.optsOpen = !chantState.optsOpen;
renderChantDock();
return;
}
if (cAct === 'minimize') {
chantState.dockMinimized = !chantState.dockMinimized;
syncDockVisibility();
return;
}
if (cAct === 'cycle-tempo') {
if (isAntiphonLocked()) return;
var tOrder = ['normal', 'brisk', 'slow'];
var nextIdx = (tOrder.indexOf(state.chantTempo) + 1) % tOrder.length;
state.chantTempo = tOrder[nextIdx];
persistPrefs();
renderChantDock();
return;
}
if (cAct === 'toggle-chords') {
if (isAntiphonLocked()) return;
state.chantChords = !state.chantChords;
persistPrefs();
renderChantDock();
return;
}
if (cAct === 'play-ant') {
if (isAntiphonLocked()) return;
toggleDockAntiphon();
} else if (cAct === 'prev-step') {
if (isAntiphonLocked()) return;
if (player) player.stopScore();
stopAntiphonHold(true);
resetAntiphonCursor();
clearScoreHighlights(chantState.toneScoreDomId);
stopBellowsAnim();
chantState.bellowsAir = 1;
chantState.phase = 'idle';
chantState.stepIdx = Math.max(0, Math.min(chantState.stepIdx - 1, chantState.steps.length - 1));
syncChantDockInPlace();
scrollLineIntoComfortZone(els.psalmSection.querySelector('[data-od-step="' + chantState.stepIdx + '"]'), true);
} else if (cAct === 'next-step') {
if (isAntiphonLocked()) return;
if (player) player.stopScore();
stopAntiphonHold(true);
resetAntiphonCursor();
clearScoreHighlights(chantState.toneScoreDomId);
stopBellowsAnim();
chantState.bellowsAir = 1;
chantState.phase = 'idle';
chantState.stepIdx = Math.min(Math.max(0, chantState.steps.length - 1), chantState.stepIdx + 1);
syncChantDockInPlace();
scrollLineIntoComfortZone(els.psalmSection.querySelector('[data-od-step="' + chantState.stepIdx + '"]'), true);
} else if (cAct === 'reset-step') {
if (isAntiphonLocked()) return;
if (player) player.stopScore();
stopAntiphonHold(true);
resetAntiphonCursor();
clearScoreHighlights(chantState.toneScoreDomId);
stopBellowsAnim();
chantState.bellowsAir = 1;
chantState.phase = 'idle';
chantState.stepIdx = 0;
syncChantDockInPlace();
scrollLineIntoComfortZone(els.psalmSection.querySelector('[data-od-step="0"]'));
} else if (cAct === 'toggle-tip') {
chantState.tipOpen = !chantState.tipOpen;
renderChantDock();
} else if (cAct === 'dismiss-tip') {
chantState.tipOpen = false;
state.chantTipSeen = true;
persistPrefs();
renderChantDock();
} else if (cAct === 'close-mode') {
stopAntiphonProgress();
stopAntiphonHold(true);
resetAntiphonCursor();
stopAntiphonBallLoop(true);
if (player) player.stopScore();
clearScoreHighlights(chantState.toneScoreDomId);
clearScoreHighlights(chantState.antScoreDomId);
stopBellowsAnim();
triggerChantHaptic(0);
chantState.bellowsAir = 1;
state.instrumentMode = false;
root.classList.remove('is-inst-mode');
chantState.phase = 'idle';
persistPrefs();
renderPsalmSection(resolveDailyPsalms(state.date, state.office, state.calendar));
}
return;
}
var pickerActBtn = target.closest('[data-sl-act]');
if (pickerActBtn) {
var slAct = pickerActBtn.getAttribute('data-sl-act');
if (slAct === 'close-picker') {
closePsalmPicker();
} else if (slAct === 'clear-search') {
state.pickerQuery = '';
var sIn = els.pickerLayer && els.pickerLayer.querySelector('[data-od="picker-search"]');
if (sIn) {
sIn.value = '';
if (typeof sIn.focus === 'function') sIn.focus();
}
renderPsalmPickerBody();
}
return;
}
var pickerTabBtn = target.closest('[data-sl-picker-tab]');
if (pickerTabBtn) {
state.pickerTab = pickerTabBtn.getAttribute('data-sl-picker-tab') || 'all';
var allTabBtns = els.pickerLayer ? els.pickerLayer.querySelectorAll('[data-sl-picker-tab]') : [];
for (var ti = 0; ti < allTabBtns.length; ti++) {
allTabBtns[ti].classList.toggle('is-active', allTabBtns[ti].getAttribute('data-sl-picker-tab') === state.pickerTab);
}
renderPsalmPickerBody();
return;
}
var modePickBtn = target.closest('[data-sl-mode-pick]');
if (modePickBtn) {
state.pickerModeFilter = modePickBtn.getAttribute('data-sl-mode-pick') || '';
renderPsalmPickerBody();
return;
}
var viewPickBtn = target.closest('[data-sl-view]');
if (viewPickBtn) {
state.pickerView = viewPickBtn.getAttribute('data-sl-view') === 'list' ? 'list' : 'grid';
persistPrefs();
var vBtns = els.pickerLayer ? els.pickerLayer.querySelectorAll('[data-sl-view]') : [];
for (var vi = 0; vi < vBtns.length; vi++) {
vBtns[vi].classList.toggle('is-active', vBtns[vi].getAttribute('data-sl-view') === state.pickerView);
}
renderPsalmPickerBody();
return;
}
var favRowBtn = target.closest('[data-sl-fav]');
if (favRowBtn) {
var fSlug = favRowBtn.getAttribute('data-sl-fav');
toggleFavoriteSlug(fSlug);
renderPsalmPicker();
renderPsalmSection(resolveDailyPsalms(state.date, state.office, state.calendar));
return;
}
var pickTodayBtn = target.closest('[data-sl-pick-today]');
if (pickTodayBtn) {
var parts = (pickTodayBtn.getAttribute('data-sl-pick-today') || '').split('|');
state.office = parts[0] || state.office;
state.vespersPick = Number(parts[1]) || 0;
selectPsalmSlug(null);
return;
}
var pickSlugBtn = target.closest('[data-sl-pick]');
if (pickSlugBtn) {
selectPsalmSlug(pickSlugBtn.getAttribute('data-sl-pick'));
return;
}
var offBtn = target.closest('[data-sl-office]');
if (offBtn) {
  state.office = offBtn.getAttribute('data-sl-office') || 'morning';
  state.selectedPsalmSlug = null;
  state.forceFullChapter = false;
  chantState.stepIdx = 0;
  renderPsalmSection(resolveDailyPsalms(state.date, state.office, state.calendar));
  return;
}
var vespersBtn = target.closest('[data-od-vespers]');
if (vespersBtn) {
state.vespersPick = Number(vespersBtn.getAttribute('data-od-vespers')) || 0;
state.selectedPsalmSlug = null;
state.forceFullChapter = false;
chantState.stepIdx = 0;
renderPsalmSection(resolveDailyPsalms(state.date, state.office, state.calendar));
return;
}
var actBtn = target.closest('[data-od-act]');
if (!actBtn) return;
var act = actBtn.getAttribute('data-od-act');
if (act === 'toggle-inst-mode') {
try { actBtn.blur(); } catch (_) {}
stopAntiphonHold(true);
resetAntiphonCursor();
var curPlayer = getPianoPlayer();
if (curPlayer) curPlayer.stopScore();
state.instrumentMode = !state.instrumentMode;
if (state.instrumentMode && curPlayer && typeof curPlayer.unlockAudio === 'function') {
curPlayer.unlockAudio();
}
root.classList.toggle('is-inst-mode', state.instrumentMode);
if (state.instrumentMode && !state.chantTipSeen) chantState.tipOpen = true;
chantState.phase = 'idle';
persistPrefs();
renderPsalmSection(resolveDailyPsalms(state.date, state.office, state.calendar));
if (state.instrumentMode) {
setTimeout(function () {
var firstEl = els.psalmSection.querySelector('[data-od-step="' + chantState.stepIdx + '"]');
scrollLineIntoComfortZone(firstEl);
}, 60);
}
} else if (act === 'toggle-pointing') {
state.showPointing = !state.showPointing;
persistPrefs();
renderPsalmSection(resolveDailyPsalms(state.date, state.office, state.calendar));
} else if (act === 'toggle-music') {
state.showMusic = !state.showMusic;
persistPrefs();
renderPsalmSection(resolveDailyPsalms(state.date, state.office, state.calendar));
} else if (act === 'toggle-antiphon') {
state.showAntiphon = !state.showAntiphon;
persistPrefs();
renderPsalmSection(resolveDailyPsalms(state.date, state.office, state.calendar));
} else if (act === 'play-antiphon-inline') {
if (isAntiphonLocked()) return;
toggleDockAntiphon();
} else if (act === 'psalm-full-api') {
state.forceFullChapter = true;
renderPsalmSection(resolveDailyPsalms(state.date, state.office, state.calendar));
} else if (act === 'open-picker') {
state.pickerOpen = true;
renderPsalmPicker();
setTimeout(function () {
var sEl = els.pickerLayer && els.pickerLayer.querySelector('[data-od="picker-search"]');
if (sEl && typeof sEl.focus === 'function' && (typeof window === 'undefined' || window.innerWidth > 620)) {
sEl.focus();
}
}, 30);
} else if (act === 'prev-psalm') {
stepPsalm(-1);
} else if (act === 'next-psalm') {
stepPsalm(1);
} else if (act === 'psalm-back-today') {
selectPsalmSlug(null);
} else if (act === 'toggle-fav-current') {
var fInfo = resolveDailyPsalms(state.date, state.office, state.calendar);
var fRef = state.office === 'evening' ? fInfo.all.v[state.vespersPick] : fInfo.primary;
var fCurSlug = state.selectedPsalmSlug || resolvePsalmSlug(fRef, state.psalterIndex);
if (fCurSlug) {
toggleFavoriteSlug(fCurSlug);
renderPsalmSection(fInfo);
}
} else if (act === 'psalm-salterio-back' || act === 'retry-psalm') {
if (act === 'psalm-salterio-back') state.forceFullChapter = false;
renderPsalmSection(resolveDailyPsalms(state.date, state.office, state.calendar));
}
});
root.addEventListener('input', function (ev) {
var target = ev.target;
var attr = target && target.getAttribute('data-od');
if (attr === 'picker-search') {
state.pickerQuery = target.value || '';
renderPsalmPickerBody();
}
});
root.addEventListener('change', function (ev) {
var target = ev.target;
var attr = target && target.getAttribute('data-od');
if (attr === 'psalm-select') {
state.selectedPsalmSlug = target.value || null;
state.selectedModeOverride = null;
state.forceFullChapter = false;
chantState.stepIdx = 0;
renderPsalmSection(resolveDailyPsalms(state.date, state.office, state.calendar));
} else if (attr === 'tone-select') {
state.selectedModeOverride = target.value || null;
chantState.toneMeasures = null;
chantState.toneSvgHtml = '';
chantState.toneSvgModeKey = null;
chantState.stepIdx = 0;
renderPsalmSection(resolveDailyPsalms(state.date, state.office, state.calendar));
}
});
if (typeof IntersectionObserver !== 'undefined' && els.psalmSection) {
var psalmObs = new IntersectionObserver(function (entries) {
if (entries && entries[0]) {
chantState.psalmInView = entries[0].isIntersecting || checkPsalmInViewport();
syncDockVisibility();
}
}, { threshold: [0, 0.04] });
psalmObs.observe(els.psalmSection);
}
var scrollTicking = false;
window.addEventListener('scroll', function () {
if (!state.instrumentMode || scrollTicking) return;
scrollTicking = true;
setTimeout(function () {
scrollTicking = false;
var inView = checkPsalmInViewport();
if (inView !== chantState.psalmInView) {
chantState.psalmInView = inView;
syncDockVisibility();
}
}, 90);
}, { passive: true });
var resizeTimer = null;
var lastScoreViewportWidth = (typeof window !== 'undefined' && isFinite(window.innerWidth)) ? window.innerWidth : 0;
window.addEventListener('resize', function () {
var curW = (typeof window !== 'undefined' && isFinite(window.innerWidth)) ? window.innerWidth : 0;
if (Math.abs(curW - lastScoreViewportWidth) < 24) return;
lastScoreViewportWidth = curW;
if (!state.psalmOpen || !state.showMusic || !verovioState.tk) return;
clearTimeout(resizeTimer);
resizeTimer = setTimeout(function () {
if (!state.calendar || !state.psalmOpen || !state.showMusic) return;
if (isAnyScorePlaying()) return;
renderPsalmSection(resolveDailyPsalms(state.date, state.office, state.calendar));
}, 350);
});
try {
await loadAllData();
var slBadgeEl = document.getElementById('hmSlBadge');
if (slBadgeEl && state.psalterIndex) slBadgeEl.textContent = String(Object.keys(state.psalterIndex).length);
window.__CANTATA_SALTERIO__ = {
  syncHostTheme: function (hmTheme, hmScale, hmLarge) {
    state.surface = hmTheme === 'dark' ? 'night' : (hmTheme === 'sepia' ? 'paper' : 'light');
    state.fontScale = Number(((hmScale || 1) * (hmLarge ? 1.32 : 1.15)).toFixed(2));
    applySurfaceAndScale();
  },
  onHostTabActive: function (isActive) {
    if (!isActive) {
      if (state.pickerOpen) closePsalmPicker();
      chantState.psalmInView = false;
      syncDockVisibility();
      var p = getPianoPlayer();
      if (p) p.stopScore();
    } else {
      var hmState = window.__HL_HYMN_APP__ && window.__HL_HYMN_APP__.getState ? window.__HL_HYMN_APP__.getState() : null;
      if (hmState && window.__CANTATA_SALTERIO__.syncHostTheme) {
        window.__CANTATA_SALTERIO__.syncHostTheme(hmState.theme, hmState.fontScale, hmState.largeMode);
      }
      setTimeout(function () {
        chantState.psalmInView = checkPsalmInViewport();
        syncDockVisibility();
        if (state.calendar) {
          var existingSvg = els.psalmSection && els.psalmSection.querySelector('svg');
          if (state._needsVisibleScoreMount || (state.showMusic && !existingSvg)) {
            state._needsVisibleScoreMount = false;
            renderPsalmSection(resolveDailyPsalms(state.date, state.office, state.calendar));
          }
        }
      }, 40);
    }
  }
};
var initHmState = window.__HL_HYMN_APP__ && window.__HL_HYMN_APP__.getState ? window.__HL_HYMN_APP__.getState() : null;
if (initHmState) window.__CANTATA_SALTERIO__.syncHostTheme(initHmState.theme, initHmState.fontScale, initHmState.largeMode);
if (urlInitPsalm) {
if (state.psalterIndex && state.psalterIndex[urlInitPsalm]) {
state.selectedPsalmSlug = urlInitPsalm;
} else {
var resolvedUrlSlug = resolvePsalmSlug(urlInitPsalm, state.psalterIndex);
if (resolvedUrlSlug) state.selectedPsalmSlug = resolvedUrlSlug;
}
}
await renderAll();
} catch (err) {
root.innerHTML = '<div class="od-error-box">Error al inicializar Salterio: ' + escapeHtml(err && err.message ? err.message : err) + '</div>';
}
}
var _salterioBooted = false;
function boot() {
if (_salterioBooted) return;
var root = document.getElementById('salterio-app');
if (!root) return;
_salterioBooted = true;
initApp(root);
}
window.__CANTATA_BOOT_SALTERIO__ = boot;
function scheduleBoot() {
var hostWrap = document.getElementById('hmViewSalterio');
var wantsNow = !hostWrap || !hostWrap.hidden || (typeof window !== 'undefined' && /[?&](?:vista=salterio|salmo=)/i.test(window.location.search || ''));
if (wantsNow) {
boot();
return;
}
var idleFn = window.requestIdleCallback || function (cb) { setTimeout(cb, 900); };
idleFn(function () { boot(); }, { timeout: 1500 });
}
if (typeof module !== 'undefined' && module.exports) {
module.exports = {
computeEaster: computeEaster,
getAdvent1: getAdvent1,
diffDays: diffDays,
resolveDailySeason: resolveDailySeason,
resolveDailyPsalms: resolveDailyPsalms,
normalizeRefForApi: normalizeRefForApi,
parseQueryForBolls: parseQueryForBolls,
TRANSLATIONS: TRANSLATIONS,
resolvePsalmSlug: resolvePsalmSlug,
psalmCoversRequestedRange: psalmCoversRequestedRange,
formatPointed: formatPointed,
splitPointedHalfVerse: splitPointedHalfVerse,
CLASSIC_PSALM_SLUGS: CLASSIC_PSALM_SLUGS,
getPsalmSortTuple: getPsalmSortTuple,
sortPsalmSlugs: sortPsalmSlugs,
extractPsalmIncipit: extractPsalmIncipit,
getPsalmTileLabel: getPsalmTileLabel,
filterPsalms: filterPsalms
};
return;
}
if (document.readyState === 'loading') {
document.addEventListener('DOMContentLoaded', scheduleBoot);
} else {
scheduleBoot();
}
window.addEventListener('mercury:load', scheduleBoot);
})();;

/* Cantata — Impresa Masthead Init */
(function () {
  'use strict';
  function initCantataImpresa() {
    var root = document.getElementById('himnario-app');
    if (!root || root.getAttribute('data-hl-patch') === '1') return;
    if (!root.querySelector('.hm-topbar')) return;
    root.setAttribute('data-hl-patch', '1');
    root.setAttribute('data-edition', 'hl');

    /* Inject Cantata Impresa Architectural Masthead (zero MutationObserver overhead) */
    if (!root.querySelector('.hl-masthead')) {
      var mast = document.createElement('header');
      mast.className = 'hl-masthead';
      mast.innerHTML =
        '<div class="hl-masthead-left">' +
          '<svg class="hl-emblem-svg" viewBox="0 0 48 48" aria-hidden="true">' +
            '<path d="M18 4 H30 V18 H44 V30 H30 V44 H18 V30 H4 V18 H18 Z" fill="none" stroke="#8e8c8d" stroke-width="1.6"/>' +
            '<path d="M24 10 V38 M10 24 H38" stroke="#b31038" stroke-width="2.2" stroke-linecap="square"/>' +
          '</svg>' +
          '<div class="hl-masthead-titles">' +
            '<h1 class="hl-masthead-title">CANTATA</h1>' +
            '<span class="hl-masthead-sub">Aprender los Tesoros de la Musica Luterana</span>' +
          '</div>' +
        '</div>' +
        '<div class="hl-masthead-folio">Producido por la Mision Luterana de Puerto Rico</div>';
      root.insertBefore(mast, root.firstChild);
    }
  }

  if (document.readyState === 'loading') {
    document.addEventListener('DOMContentLoaded', initCantataImpresa);
  } else {
    initCantataImpresa();
  }
  window.addEventListener('mercury:load', initCantataImpresa);
})();;

import Collatz.MCycles.SimdPyramidKernel

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Collatz.MCycles.M67Cert.C01_001

open Collatz.MCycles.SimdPyramidKernel

private theorem s0 : checkTreeRange 24 14 9 48 66 254 255 3 61700083947701050740334598 = true := by decide +kernel
private theorem s1 : checkTreeRange 24 14 9 48 66 255 258 3 61700083947701050740334598 = true := by decide +kernel
private theorem s2 : checkTreeRange 24 14 9 48 66 258 260 3 61700083947701050740334598 = true := by decide +kernel
private theorem s3 : checkTreeRange 24 14 9 48 66 260 261 3 61700083947701050740334598 = true := by decide +kernel
private theorem s4 : checkTreeRange 24 14 9 48 66 261 263 3 61700083947701050740334598 = true := by decide +kernel
private theorem s5 : checkTreeRange 24 14 9 48 66 263 264 3 61700083947701050740334598 = true := by decide +kernel
private theorem s6 : checkTreeRange 24 14 9 48 66 264 265 3 61700083947701050740334598 = true := by decide +kernel
private theorem s7 : checkTreeRange 24 14 9 48 66 265 266 3 61700083947701050740334598 = true := by decide +kernel
private theorem s8 : checkTreeRange 24 14 9 48 66 266 268 3 61700083947701050740334598 = true := by decide +kernel
private theorem s9 : checkTreeRange 24 14 9 48 66 268 269 3 61700083947701050740334598 = true := by decide +kernel
private theorem s10 : checkTreeRange 24 14 9 48 66 269 270 3 61700083947701050740334598 = true := by decide +kernel
private theorem s11 : checkTreeRange 24 14 9 48 66 270 271 3 61700083947701050740334598 = true := by decide +kernel
private theorem s12 : checkTreeRange 24 14 9 48 66 271 272 3 61700083947701050740334598 = true := by decide +kernel
private theorem s13 : checkTreeRange 24 14 9 48 66 272 273 3 61700083947701050740334598 = true := by decide +kernel
private theorem s14 : checkTreeRange 24 14 9 48 66 273 274 3 61700083947701050740334598 = true := by decide +kernel
private theorem s15 : checkTreeRange 24 14 9 48 66 274 276 3 61700083947701050740334598 = true := by decide +kernel
private theorem s16 : checkTreeRange 24 14 9 48 66 276 277 3 61700083947701050740334598 = true := by decide +kernel
private theorem s17 : checkTreeRange 24 14 9 48 66 277 278 3 61700083947701050740334598 = true := by decide +kernel
private theorem s18 : checkTreeRange 24 14 9 48 66 278 279 3 61700083947701050740334598 = true := by decide +kernel
private theorem s19 : checkTreeRange 24 14 9 48 66 279 280 3 61700083947701050740334598 = true := by decide +kernel
private theorem s20 : checkTreeRange 24 14 9 48 66 280 281 3 61700083947701050740334598 = true := by decide +kernel
private theorem s21 : checkTreeRange 24 14 9 48 66 281 282 3 61700083947701050740334598 = true := by decide +kernel
private theorem s22 : checkTreeRange 24 14 9 48 66 282 283 3 61700083947701050740334598 = true := by decide +kernel
private theorem s23 : checkTreeRange 24 14 9 48 66 283 284 3 61700083947701050740334598 = true := by decide +kernel
private theorem s24 : checkTreeRange 24 14 9 48 66 284 285 3 61700083947701050740334598 = true := by decide +kernel
private theorem s25 : checkTreeRange 24 14 9 48 66 285 286 3 61700083947701050740334598 = true := by decide +kernel
private theorem s26 : checkTreeRange 24 14 9 48 66 286 287 3 61700083947701050740334598 = true := by decide +kernel
private theorem s27 : checkTreeRange 24 14 9 48 66 287 290 3 61700083947701050740334598 = true := by decide +kernel
private theorem s28 : checkTreeRange 24 14 9 48 66 290 292 3 61700083947701050740334598 = true := by decide +kernel
private theorem s29 : checkTreeRange 24 14 9 48 66 292 294 3 61700083947701050740334598 = true := by decide +kernel
private theorem s30 : checkTreeRange 24 14 9 48 66 294 295 3 61700083947701050740334598 = true := by decide +kernel
private theorem s31 : checkTreeRange 24 14 9 48 66 295 296 3 61700083947701050740334598 = true := by decide +kernel
private theorem s32 : checkTreeRange 24 14 9 48 66 296 297 3 61700083947701050740334598 = true := by decide +kernel
private theorem s33 : checkTreeRange 24 14 9 48 66 297 298 3 61700083947701050740334598 = true := by decide +kernel
private theorem s34 : checkTreeRange 24 14 9 48 66 298 299 3 61700083947701050740334598 = true := by decide +kernel
private theorem s35 : checkTreeRange 24 14 9 48 66 299 300 3 61700083947701050740334598 = true := by decide +kernel
private theorem s36 : checkTreeRange 24 14 9 48 66 300 301 3 61700083947701050740334598 = true := by decide +kernel
private theorem s37 : checkTreeRange 24 14 9 48 66 301 303 3 61700083947701050740334598 = true := by decide +kernel
private theorem s38 : checkTreeRange 24 14 9 48 66 303 305 3 61700083947701050740334598 = true := by decide +kernel
private theorem s39 : checkTreeRange 24 14 9 48 66 305 308 3 61700083947701050740334598 = true := by decide +kernel
private theorem s40 : checkTreeRange 24 14 9 48 66 308 310 3 61700083947701050740334598 = true := by decide +kernel
private theorem s41 : checkTreeRange 24 14 9 48 66 310 311 3 61700083947701050740334598 = true := by decide +kernel
private theorem s42 : checkTreeRange 24 14 9 48 66 311 317 3 61700083947701050740334598 = true := by decide +kernel
private theorem s43 : checkTreeRange 24 14 9 48 66 317 327 3 61700083947701050740334598 = true := by decide +kernel
private theorem s44 : checkTreeRange 24 14 9 48 66 327 328 3 61700083947701050740334598 = true := by decide +kernel
private theorem s45 : checkTreeRange 24 14 9 48 66 328 329 3 61700083947701050740334598 = true := by decide +kernel
private theorem s46 : checkTreeRange 24 14 9 48 66 329 330 3 61700083947701050740334598 = true := by decide +kernel
private theorem s47 : checkTreeRange 24 14 9 48 66 330 333 3 61700083947701050740334598 = true := by decide +kernel
private theorem s48 : checkTreeRange 24 14 9 48 66 333 348 3 61700083947701050740334598 = true := by decide +kernel
private theorem s49 : checkTreeRange 24 14 9 48 66 348 350 3 61700083947701050740334598 = true := by decide +kernel
private theorem s50 : checkTreeRange 24 14 9 48 66 350 351 3 61700083947701050740334598 = true := by decide +kernel
private theorem s51 : checkTreeRange 24 14 9 48 66 351 352 3 61700083947701050740334598 = true := by decide +kernel
private theorem s52 : checkTreeRange 24 14 9 48 66 352 353 3 61700083947701050740334598 = true := by decide +kernel
private theorem s53 : checkTreeRange 24 14 9 48 66 353 354 3 61700083947701050740334598 = true := by decide +kernel
private theorem s54 : checkTreeRange 24 14 9 48 66 354 355 3 61700083947701050740334598 = true := by decide +kernel
private theorem s55 : checkTreeRange 24 14 9 48 66 355 356 3 61700083947701050740334598 = true := by decide +kernel
private theorem s56 : checkTreeRange 24 14 9 48 66 356 357 3 61700083947701050740334598 = true := by decide +kernel
private theorem s57 : checkTreeRange 24 14 9 48 66 357 358 3 61700083947701050740334598 = true := by decide +kernel
private theorem s58 : checkTreeRange 24 14 9 48 66 358 359 3 61700083947701050740334598 = true := by decide +kernel
private theorem s59 : checkTreeRange 24 14 9 48 66 359 360 3 61700083947701050740334598 = true := by decide +kernel
private theorem s60 : checkTreeRange 24 14 9 48 66 360 361 3 61700083947701050740334598 = true := by decide +kernel
private theorem s61 : checkTreeRange 24 14 9 48 66 361 363 3 61700083947701050740334598 = true := by decide +kernel
private theorem s62 : checkTreeRange 24 14 9 48 66 363 365 3 61700083947701050740334598 = true := by decide +kernel
private theorem s63 : checkTreeRange 24 14 9 48 66 365 366 3 61700083947701050740334598 = true := by decide +kernel
private theorem s64 : checkTreeRange 24 14 9 48 66 366 367 3 61700083947701050740334598 = true := by decide +kernel
private theorem s65 : checkTreeRange 24 14 9 48 66 367 368 3 61700083947701050740334598 = true := by decide +kernel
private theorem s66 : checkTreeRange 24 14 9 48 66 368 370 3 61700083947701050740334598 = true := by decide +kernel
private theorem s67 : checkTreeRange 24 14 9 48 66 370 371 3 61700083947701050740334598 = true := by decide +kernel
private theorem s68 : checkTreeRange 24 14 9 48 66 371 372 3 61700083947701050740334598 = true := by decide +kernel
private theorem s69 : checkTreeRange 24 14 9 48 66 372 380 3 61700083947701050740334598 = true := by decide +kernel
private theorem s70 : checkTreeRange 24 14 9 48 66 380 381 3 61700083947701050740334598 = true := by decide +kernel
private theorem s71 : checkTreeRange 24 14 9 48 66 381 383 3 61700083947701050740334598 = true := by decide +kernel
private theorem s72 : checkTreeRange 24 14 9 48 66 383 386 3 61700083947701050740334598 = true := by decide +kernel
private theorem s73 : checkTreeRange 24 14 9 48 66 386 388 3 61700083947701050740334598 = true := by decide +kernel
private theorem s74 : checkTreeRange 24 14 9 48 66 388 390 3 61700083947701050740334598 = true := by decide +kernel
private theorem s75 : checkTreeRange 24 14 9 48 66 390 391 3 61700083947701050740334598 = true := by decide +kernel
private theorem s76 : checkTreeRange 24 14 9 48 66 391 392 3 61700083947701050740334598 = true := by decide +kernel
private theorem s77 : checkTreeRange 24 14 9 48 66 392 394 3 61700083947701050740334598 = true := by decide +kernel
private theorem s78 : checkTreeRange 24 14 9 48 66 394 395 3 61700083947701050740334598 = true := by decide +kernel
private theorem s79 : checkTreeRange 24 14 9 48 66 395 400 3 61700083947701050740334598 = true := by decide +kernel
private theorem s80 : checkTreeRange 24 14 9 48 66 400 401 3 61700083947701050740334598 = true := by decide +kernel
private theorem s81 : checkTreeRange 24 14 9 48 66 401 403 3 61700083947701050740334598 = true := by decide +kernel
private theorem s82 : checkTreeRange 24 14 9 48 66 403 404 3 61700083947701050740334598 = true := by decide +kernel
private theorem s83 : checkTreeRange 24 14 9 48 66 404 405 3 61700083947701050740334598 = true := by decide +kernel
private theorem s84 : checkTreeRange 24 14 9 48 66 405 407 3 61700083947701050740334598 = true := by decide +kernel
private theorem s85 : checkTreeRange 24 14 9 48 66 407 408 3 61700083947701050740334598 = true := by decide +kernel
private theorem s86 : checkTreeRange 24 14 9 48 66 408 409 3 61700083947701050740334598 = true := by decide +kernel
private theorem s87 : checkTreeRange 24 14 9 48 66 409 410 3 61700083947701050740334598 = true := by decide +kernel
private theorem s88 : checkTreeRange 24 14 9 48 66 410 411 3 61700083947701050740334598 = true := by decide +kernel
private theorem s89 : checkTreeRange 24 14 9 48 66 411 412 3 61700083947701050740334598 = true := by decide +kernel
private theorem s90 : checkTreeRange 24 14 9 48 66 412 413 3 61700083947701050740334598 = true := by decide +kernel
private theorem s91 : checkTreeRange 24 14 9 48 66 413 414 3 61700083947701050740334598 = true := by decide +kernel
private theorem s92 : checkTreeRange 24 14 9 48 66 414 415 3 61700083947701050740334598 = true := by decide +kernel
private theorem s93 : checkTreeRange 24 14 9 48 66 415 416 3 61700083947701050740334598 = true := by decide +kernel
private theorem s94 : checkTreeRange 24 14 9 48 66 416 417 3 61700083947701050740334598 = true := by decide +kernel
private theorem s95 : checkTreeRange 24 14 9 48 66 417 418 3 61700083947701050740334598 = true := by decide +kernel
private theorem s96 : checkTreeRange 24 14 9 48 66 418 419 3 61700083947701050740334598 = true := by decide +kernel
private theorem s97 : checkTreeRange 24 14 9 48 66 419 420 3 61700083947701050740334598 = true := by decide +kernel
private theorem s98 : checkTreeRange 24 14 9 48 66 420 421 3 61700083947701050740334598 = true := by decide +kernel
private theorem s99 : checkTreeRange 24 14 9 48 66 421 422 3 61700083947701050740334598 = true := by decide +kernel

theorem part : CertTreeRange 24 14 9 48 66 3 61700083947701050740334598 254 422 :=
  (.join (.join (.join (.join (.join (.join (.leaf s0) (.join (.leaf s1) (.leaf s2))) (.join (.leaf s3) (.join (.leaf s4) (.leaf s5)))) (.join (.join (.leaf s6) (.join (.leaf s7) (.leaf s8))) (.join (.leaf s9) (.join (.leaf s10) (.leaf s11))))) (.join (.join (.join (.leaf s12) (.join (.leaf s13) (.leaf s14))) (.join (.leaf s15) (.join (.leaf s16) (.leaf s17)))) (.join (.join (.leaf s18) (.join (.leaf s19) (.leaf s20))) (.join (.join (.leaf s21) (.leaf s22)) (.join (.leaf s23) (.leaf s24)))))) (.join (.join (.join (.join (.leaf s25) (.join (.leaf s26) (.leaf s27))) (.join (.leaf s28) (.join (.leaf s29) (.leaf s30)))) (.join (.join (.leaf s31) (.join (.leaf s32) (.leaf s33))) (.join (.leaf s34) (.join (.leaf s35) (.leaf s36))))) (.join (.join (.join (.leaf s37) (.join (.leaf s38) (.leaf s39))) (.join (.leaf s40) (.join (.leaf s41) (.leaf s42)))) (.join (.join (.leaf s43) (.join (.leaf s44) (.leaf s45))) (.join (.join (.leaf s46) (.leaf s47)) (.join (.leaf s48) (.leaf s49))))))) (.join (.join (.join (.join (.join (.leaf s50) (.join (.leaf s51) (.leaf s52))) (.join (.leaf s53) (.join (.leaf s54) (.leaf s55)))) (.join (.join (.leaf s56) (.join (.leaf s57) (.leaf s58))) (.join (.leaf s59) (.join (.leaf s60) (.leaf s61))))) (.join (.join (.join (.leaf s62) (.join (.leaf s63) (.leaf s64))) (.join (.leaf s65) (.join (.leaf s66) (.leaf s67)))) (.join (.join (.leaf s68) (.join (.leaf s69) (.leaf s70))) (.join (.join (.leaf s71) (.leaf s72)) (.join (.leaf s73) (.leaf s74)))))) (.join (.join (.join (.join (.leaf s75) (.join (.leaf s76) (.leaf s77))) (.join (.leaf s78) (.join (.leaf s79) (.leaf s80)))) (.join (.join (.leaf s81) (.join (.leaf s82) (.leaf s83))) (.join (.leaf s84) (.join (.leaf s85) (.leaf s86))))) (.join (.join (.join (.leaf s87) (.join (.leaf s88) (.leaf s89))) (.join (.leaf s90) (.join (.leaf s91) (.leaf s92)))) (.join (.join (.leaf s93) (.join (.leaf s94) (.leaf s95))) (.join (.join (.leaf s96) (.leaf s97)) (.join (.leaf s98) (.leaf s99))))))))

end Collatz.MCycles.M67Cert.C01_001

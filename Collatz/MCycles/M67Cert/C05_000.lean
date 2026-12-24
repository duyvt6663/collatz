import Collatz.MCycles.SimdPyramidKernel

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Collatz.MCycles.M67Cert.C05_000

open Collatz.MCycles.SimdPyramidKernel

private theorem s0 : checkTreeRange 27 14 6 46 47 0 22 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s1 : checkTreeRange 27 14 6 46 47 22 32 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s2 : checkTreeRange 27 14 6 46 47 32 35 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s3 : checkTreeRange 27 14 6 46 47 35 36 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s4 : checkTreeRange 27 14 6 46 47 36 40 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s5 : checkTreeRange 27 14 6 46 47 40 41 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s6 : checkTreeRange 27 14 6 46 47 41 42 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s7 : checkTreeRange 27 14 6 46 47 42 44 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s8 : checkTreeRange 27 14 6 46 47 44 45 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s9 : checkTreeRange 27 14 6 46 47 45 46 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s10 : checkTreeRange 27 14 6 46 47 46 47 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s11 : checkTreeRange 27 14 6 46 47 47 52 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s12 : checkTreeRange 27 14 6 46 47 52 59 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s13 : checkTreeRange 27 14 6 46 47 59 96 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s14 : checkTreeRange 27 14 6 46 47 96 112 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s15 : checkTreeRange 27 14 6 46 47 112 113 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s16 : checkTreeRange 27 14 6 46 47 113 114 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s17 : checkTreeRange 27 14 6 46 47 114 115 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s18 : checkTreeRange 27 14 6 46 47 115 116 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s19 : checkTreeRange 27 14 6 46 47 116 118 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s20 : checkTreeRange 27 14 6 46 47 118 123 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s21 : checkTreeRange 27 14 6 46 47 123 129 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s22 : checkTreeRange 27 14 6 46 47 129 130 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s23 : checkTreeRange 27 14 6 46 47 130 132 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s24 : checkTreeRange 27 14 6 46 47 132 133 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s25 : checkTreeRange 27 14 6 46 47 133 134 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s26 : checkTreeRange 27 14 6 46 47 134 135 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s27 : checkTreeRange 27 14 6 46 47 135 143 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s28 : checkTreeRange 27 14 6 46 47 143 152 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s29 : checkTreeRange 27 14 6 46 47 152 153 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s30 : checkTreeRange 27 14 6 46 47 153 155 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s31 : checkTreeRange 27 14 6 46 47 155 160 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s32 : checkTreeRange 27 14 6 46 47 160 162 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s33 : checkTreeRange 27 14 6 46 47 162 163 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s34 : checkTreeRange 27 14 6 46 47 163 164 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s35 : checkTreeRange 27 14 6 46 47 164 165 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s36 : checkTreeRange 27 14 6 46 47 165 166 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s37 : checkTreeRange 27 14 6 46 47 166 167 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s38 : checkTreeRange 27 14 6 46 47 167 171 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s39 : checkTreeRange 27 14 6 46 47 171 173 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s40 : checkTreeRange 27 14 6 46 47 173 174 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s41 : checkTreeRange 27 14 6 46 47 174 177 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s42 : checkTreeRange 27 14 6 46 47 177 187 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s43 : checkTreeRange 27 14 6 46 47 187 192 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s44 : checkTreeRange 27 14 6 46 47 192 193 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s45 : checkTreeRange 27 14 6 46 47 193 194 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s46 : checkTreeRange 27 14 6 46 47 194 195 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s47 : checkTreeRange 27 14 6 46 47 195 197 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s48 : checkTreeRange 27 14 6 46 47 197 199 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s49 : checkTreeRange 27 14 6 46 47 199 200 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s50 : checkTreeRange 27 14 6 46 47 200 202 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s51 : checkTreeRange 27 14 6 46 47 202 203 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s52 : checkTreeRange 27 14 6 46 47 203 210 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s53 : checkTreeRange 27 14 6 46 47 210 212 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s54 : checkTreeRange 27 14 6 46 47 212 215 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s55 : checkTreeRange 27 14 6 46 47 215 216 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s56 : checkTreeRange 27 14 6 46 47 216 217 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s57 : checkTreeRange 27 14 6 46 47 217 218 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s58 : checkTreeRange 27 14 6 46 47 218 219 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s59 : checkTreeRange 27 14 6 46 47 219 220 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s60 : checkTreeRange 27 14 6 46 47 220 221 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s61 : checkTreeRange 27 14 6 46 47 221 222 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s62 : checkTreeRange 27 14 6 46 47 222 224 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s63 : checkTreeRange 27 14 6 46 47 224 225 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s64 : checkTreeRange 27 14 6 46 47 225 226 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s65 : checkTreeRange 27 14 6 46 47 226 227 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s66 : checkTreeRange 27 14 6 46 47 227 228 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s67 : checkTreeRange 27 14 6 46 47 228 229 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s68 : checkTreeRange 27 14 6 46 47 229 230 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s69 : checkTreeRange 27 14 6 46 47 230 231 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s70 : checkTreeRange 27 14 6 46 47 231 232 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s71 : checkTreeRange 27 14 6 46 47 232 233 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s72 : checkTreeRange 27 14 6 46 47 233 234 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s73 : checkTreeRange 27 14 6 46 47 234 235 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s74 : checkTreeRange 27 14 6 46 47 235 236 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s75 : checkTreeRange 27 14 6 46 47 236 237 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s76 : checkTreeRange 27 14 6 46 47 237 238 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s77 : checkTreeRange 27 14 6 46 47 238 239 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s78 : checkTreeRange 27 14 6 46 47 239 241 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s79 : checkTreeRange 27 14 6 46 47 241 242 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s80 : checkTreeRange 27 14 6 46 47 242 243 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s81 : checkTreeRange 27 14 6 46 47 243 244 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s82 : checkTreeRange 27 14 6 46 47 244 245 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s83 : checkTreeRange 27 14 6 46 47 245 246 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s84 : checkTreeRange 27 14 6 46 47 246 247 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s85 : checkTreeRange 27 14 6 46 47 247 248 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s86 : checkTreeRange 27 14 6 46 47 248 250 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s87 : checkTreeRange 27 14 6 46 47 250 251 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s88 : checkTreeRange 27 14 6 46 47 251 252 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s89 : checkTreeRange 27 14 6 46 47 252 253 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s90 : checkTreeRange 27 14 6 46 47 253 254 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s91 : checkTreeRange 27 14 6 46 47 254 255 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s92 : checkTreeRange 27 14 6 46 47 255 288 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s93 : checkTreeRange 27 14 6 46 47 288 289 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s94 : checkTreeRange 27 14 6 46 47 289 290 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s95 : checkTreeRange 27 14 6 46 47 290 291 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s96 : checkTreeRange 27 14 6 46 47 291 292 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s97 : checkTreeRange 27 14 6 46 47 292 294 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s98 : checkTreeRange 27 14 6 46 47 294 299 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s99 : checkTreeRange 27 14 6 46 47 299 319 4 62351935074780376487635075367723021 = true := by decide +kernel

theorem part : CertTreeRange 27 14 6 46 47 4 62351935074780376487635075367723021 0 319 :=
  (.join (.join (.join (.join (.join (.join (.leaf s0) (.join (.leaf s1) (.leaf s2))) (.join (.leaf s3) (.join (.leaf s4) (.leaf s5)))) (.join (.join (.leaf s6) (.join (.leaf s7) (.leaf s8))) (.join (.leaf s9) (.join (.leaf s10) (.leaf s11))))) (.join (.join (.join (.leaf s12) (.join (.leaf s13) (.leaf s14))) (.join (.leaf s15) (.join (.leaf s16) (.leaf s17)))) (.join (.join (.leaf s18) (.join (.leaf s19) (.leaf s20))) (.join (.join (.leaf s21) (.leaf s22)) (.join (.leaf s23) (.leaf s24)))))) (.join (.join (.join (.join (.leaf s25) (.join (.leaf s26) (.leaf s27))) (.join (.leaf s28) (.join (.leaf s29) (.leaf s30)))) (.join (.join (.leaf s31) (.join (.leaf s32) (.leaf s33))) (.join (.leaf s34) (.join (.leaf s35) (.leaf s36))))) (.join (.join (.join (.leaf s37) (.join (.leaf s38) (.leaf s39))) (.join (.leaf s40) (.join (.leaf s41) (.leaf s42)))) (.join (.join (.leaf s43) (.join (.leaf s44) (.leaf s45))) (.join (.join (.leaf s46) (.leaf s47)) (.join (.leaf s48) (.leaf s49))))))) (.join (.join (.join (.join (.join (.leaf s50) (.join (.leaf s51) (.leaf s52))) (.join (.leaf s53) (.join (.leaf s54) (.leaf s55)))) (.join (.join (.leaf s56) (.join (.leaf s57) (.leaf s58))) (.join (.leaf s59) (.join (.leaf s60) (.leaf s61))))) (.join (.join (.join (.leaf s62) (.join (.leaf s63) (.leaf s64))) (.join (.leaf s65) (.join (.leaf s66) (.leaf s67)))) (.join (.join (.leaf s68) (.join (.leaf s69) (.leaf s70))) (.join (.join (.leaf s71) (.leaf s72)) (.join (.leaf s73) (.leaf s74)))))) (.join (.join (.join (.join (.leaf s75) (.join (.leaf s76) (.leaf s77))) (.join (.leaf s78) (.join (.leaf s79) (.leaf s80)))) (.join (.join (.leaf s81) (.join (.leaf s82) (.leaf s83))) (.join (.leaf s84) (.join (.leaf s85) (.leaf s86))))) (.join (.join (.join (.leaf s87) (.join (.leaf s88) (.leaf s89))) (.join (.leaf s90) (.join (.leaf s91) (.leaf s92)))) (.join (.join (.leaf s93) (.join (.leaf s94) (.leaf s95))) (.join (.join (.leaf s96) (.leaf s97)) (.join (.leaf s98) (.leaf s99))))))))

end Collatz.MCycles.M67Cert.C05_000

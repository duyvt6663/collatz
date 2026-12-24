import Collatz.MCycles.SimdPyramidKernel

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Collatz.MCycles.M67Cert.C01_000

open Collatz.MCycles.SimdPyramidKernel

private theorem s0 : checkTreeRange 24 14 9 48 66 0 29 3 61700083947701050740334598 = true := by decide +kernel
private theorem s1 : checkTreeRange 24 14 9 48 66 29 31 3 61700083947701050740334598 = true := by decide +kernel
private theorem s2 : checkTreeRange 24 14 9 48 66 31 42 3 61700083947701050740334598 = true := by decide +kernel
private theorem s3 : checkTreeRange 24 14 9 48 66 42 49 3 61700083947701050740334598 = true := by decide +kernel
private theorem s4 : checkTreeRange 24 14 9 48 66 49 56 3 61700083947701050740334598 = true := by decide +kernel
private theorem s5 : checkTreeRange 24 14 9 48 66 56 57 3 61700083947701050740334598 = true := by decide +kernel
private theorem s6 : checkTreeRange 24 14 9 48 66 57 59 3 61700083947701050740334598 = true := by decide +kernel
private theorem s7 : checkTreeRange 24 14 9 48 66 59 63 3 61700083947701050740334598 = true := by decide +kernel
private theorem s8 : checkTreeRange 24 14 9 48 66 63 68 3 61700083947701050740334598 = true := by decide +kernel
private theorem s9 : checkTreeRange 24 14 9 48 66 68 69 3 61700083947701050740334598 = true := by decide +kernel
private theorem s10 : checkTreeRange 24 14 9 48 66 69 71 3 61700083947701050740334598 = true := by decide +kernel
private theorem s11 : checkTreeRange 24 14 9 48 66 71 72 3 61700083947701050740334598 = true := by decide +kernel
private theorem s12 : checkTreeRange 24 14 9 48 66 72 76 3 61700083947701050740334598 = true := by decide +kernel
private theorem s13 : checkTreeRange 24 14 9 48 66 76 77 3 61700083947701050740334598 = true := by decide +kernel
private theorem s14 : checkTreeRange 24 14 9 48 66 77 79 3 61700083947701050740334598 = true := by decide +kernel
private theorem s15 : checkTreeRange 24 14 9 48 66 79 80 3 61700083947701050740334598 = true := by decide +kernel
private theorem s16 : checkTreeRange 24 14 9 48 66 80 81 3 61700083947701050740334598 = true := by decide +kernel
private theorem s17 : checkTreeRange 24 14 9 48 66 81 82 3 61700083947701050740334598 = true := by decide +kernel
private theorem s18 : checkTreeRange 24 14 9 48 66 82 83 3 61700083947701050740334598 = true := by decide +kernel
private theorem s19 : checkTreeRange 24 14 9 48 66 83 84 3 61700083947701050740334598 = true := by decide +kernel
private theorem s20 : checkTreeRange 24 14 9 48 66 84 85 3 61700083947701050740334598 = true := by decide +kernel
private theorem s21 : checkTreeRange 24 14 9 48 66 85 86 3 61700083947701050740334598 = true := by decide +kernel
private theorem s22 : checkTreeRange 24 14 9 48 66 86 87 3 61700083947701050740334598 = true := by decide +kernel
private theorem s23 : checkTreeRange 24 14 9 48 66 87 89 3 61700083947701050740334598 = true := by decide +kernel
private theorem s24 : checkTreeRange 24 14 9 48 66 89 90 3 61700083947701050740334598 = true := by decide +kernel
private theorem s25 : checkTreeRange 24 14 9 48 66 90 91 3 61700083947701050740334598 = true := by decide +kernel
private theorem s26 : checkTreeRange 24 14 9 48 66 91 93 3 61700083947701050740334598 = true := by decide +kernel
private theorem s27 : checkTreeRange 24 14 9 48 66 93 94 3 61700083947701050740334598 = true := by decide +kernel
private theorem s28 : checkTreeRange 24 14 9 48 66 94 95 3 61700083947701050740334598 = true := by decide +kernel
private theorem s29 : checkTreeRange 24 14 9 48 66 95 99 3 61700083947701050740334598 = true := by decide +kernel
private theorem s30 : checkTreeRange 24 14 9 48 66 99 105 3 61700083947701050740334598 = true := by decide +kernel
private theorem s31 : checkTreeRange 24 14 9 48 66 105 108 3 61700083947701050740334598 = true := by decide +kernel
private theorem s32 : checkTreeRange 24 14 9 48 66 108 110 3 61700083947701050740334598 = true := by decide +kernel
private theorem s33 : checkTreeRange 24 14 9 48 66 110 111 3 61700083947701050740334598 = true := by decide +kernel
private theorem s34 : checkTreeRange 24 14 9 48 66 111 120 3 61700083947701050740334598 = true := by decide +kernel
private theorem s35 : checkTreeRange 24 14 9 48 66 120 122 3 61700083947701050740334598 = true := by decide +kernel
private theorem s36 : checkTreeRange 24 14 9 48 66 122 123 3 61700083947701050740334598 = true := by decide +kernel
private theorem s37 : checkTreeRange 24 14 9 48 66 123 135 3 61700083947701050740334598 = true := by decide +kernel
private theorem s38 : checkTreeRange 24 14 9 48 66 135 138 3 61700083947701050740334598 = true := by decide +kernel
private theorem s39 : checkTreeRange 24 14 9 48 66 138 140 3 61700083947701050740334598 = true := by decide +kernel
private theorem s40 : checkTreeRange 24 14 9 48 66 140 142 3 61700083947701050740334598 = true := by decide +kernel
private theorem s41 : checkTreeRange 24 14 9 48 66 142 143 3 61700083947701050740334598 = true := by decide +kernel
private theorem s42 : checkTreeRange 24 14 9 48 66 143 145 3 61700083947701050740334598 = true := by decide +kernel
private theorem s43 : checkTreeRange 24 14 9 48 66 145 146 3 61700083947701050740334598 = true := by decide +kernel
private theorem s44 : checkTreeRange 24 14 9 48 66 146 147 3 61700083947701050740334598 = true := by decide +kernel
private theorem s45 : checkTreeRange 24 14 9 48 66 147 148 3 61700083947701050740334598 = true := by decide +kernel
private theorem s46 : checkTreeRange 24 14 9 48 66 148 149 3 61700083947701050740334598 = true := by decide +kernel
private theorem s47 : checkTreeRange 24 14 9 48 66 149 150 3 61700083947701050740334598 = true := by decide +kernel
private theorem s48 : checkTreeRange 24 14 9 48 66 150 151 3 61700083947701050740334598 = true := by decide +kernel
private theorem s49 : checkTreeRange 24 14 9 48 66 151 152 3 61700083947701050740334598 = true := by decide +kernel
private theorem s50 : checkTreeRange 24 14 9 48 66 152 154 3 61700083947701050740334598 = true := by decide +kernel
private theorem s51 : checkTreeRange 24 14 9 48 66 154 155 3 61700083947701050740334598 = true := by decide +kernel
private theorem s52 : checkTreeRange 24 14 9 48 66 155 158 3 61700083947701050740334598 = true := by decide +kernel
private theorem s53 : checkTreeRange 24 14 9 48 66 158 161 3 61700083947701050740334598 = true := by decide +kernel
private theorem s54 : checkTreeRange 24 14 9 48 66 161 162 3 61700083947701050740334598 = true := by decide +kernel
private theorem s55 : checkTreeRange 24 14 9 48 66 162 163 3 61700083947701050740334598 = true := by decide +kernel
private theorem s56 : checkTreeRange 24 14 9 48 66 163 164 3 61700083947701050740334598 = true := by decide +kernel
private theorem s57 : checkTreeRange 24 14 9 48 66 164 165 3 61700083947701050740334598 = true := by decide +kernel
private theorem s58 : checkTreeRange 24 14 9 48 66 165 166 3 61700083947701050740334598 = true := by decide +kernel
private theorem s59 : checkTreeRange 24 14 9 48 66 166 167 3 61700083947701050740334598 = true := by decide +kernel
private theorem s60 : checkTreeRange 24 14 9 48 66 167 168 3 61700083947701050740334598 = true := by decide +kernel
private theorem s61 : checkTreeRange 24 14 9 48 66 168 169 3 61700083947701050740334598 = true := by decide +kernel
private theorem s62 : checkTreeRange 24 14 9 48 66 169 170 3 61700083947701050740334598 = true := by decide +kernel
private theorem s63 : checkTreeRange 24 14 9 48 66 170 171 3 61700083947701050740334598 = true := by decide +kernel
private theorem s64 : checkTreeRange 24 14 9 48 66 171 172 3 61700083947701050740334598 = true := by decide +kernel
private theorem s65 : checkTreeRange 24 14 9 48 66 172 173 3 61700083947701050740334598 = true := by decide +kernel
private theorem s66 : checkTreeRange 24 14 9 48 66 173 174 3 61700083947701050740334598 = true := by decide +kernel
private theorem s67 : checkTreeRange 24 14 9 48 66 174 175 3 61700083947701050740334598 = true := by decide +kernel
private theorem s68 : checkTreeRange 24 14 9 48 66 175 176 3 61700083947701050740334598 = true := by decide +kernel
private theorem s69 : checkTreeRange 24 14 9 48 66 176 177 3 61700083947701050740334598 = true := by decide +kernel
private theorem s70 : checkTreeRange 24 14 9 48 66 177 178 3 61700083947701050740334598 = true := by decide +kernel
private theorem s71 : checkTreeRange 24 14 9 48 66 178 182 3 61700083947701050740334598 = true := by decide +kernel
private theorem s72 : checkTreeRange 24 14 9 48 66 182 185 3 61700083947701050740334598 = true := by decide +kernel
private theorem s73 : checkTreeRange 24 14 9 48 66 185 186 3 61700083947701050740334598 = true := by decide +kernel
private theorem s74 : checkTreeRange 24 14 9 48 66 186 187 3 61700083947701050740334598 = true := by decide +kernel
private theorem s75 : checkTreeRange 24 14 9 48 66 187 188 3 61700083947701050740334598 = true := by decide +kernel
private theorem s76 : checkTreeRange 24 14 9 48 66 188 189 3 61700083947701050740334598 = true := by decide +kernel
private theorem s77 : checkTreeRange 24 14 9 48 66 189 190 3 61700083947701050740334598 = true := by decide +kernel
private theorem s78 : checkTreeRange 24 14 9 48 66 190 191 3 61700083947701050740334598 = true := by decide +kernel
private theorem s79 : checkTreeRange 24 14 9 48 66 191 195 3 61700083947701050740334598 = true := by decide +kernel
private theorem s80 : checkTreeRange 24 14 9 48 66 195 197 3 61700083947701050740334598 = true := by decide +kernel
private theorem s81 : checkTreeRange 24 14 9 48 66 197 198 3 61700083947701050740334598 = true := by decide +kernel
private theorem s82 : checkTreeRange 24 14 9 48 66 198 199 3 61700083947701050740334598 = true := by decide +kernel
private theorem s83 : checkTreeRange 24 14 9 48 66 199 202 3 61700083947701050740334598 = true := by decide +kernel
private theorem s84 : checkTreeRange 24 14 9 48 66 202 216 3 61700083947701050740334598 = true := by decide +kernel
private theorem s85 : checkTreeRange 24 14 9 48 66 216 230 3 61700083947701050740334598 = true := by decide +kernel
private theorem s86 : checkTreeRange 24 14 9 48 66 230 232 3 61700083947701050740334598 = true := by decide +kernel
private theorem s87 : checkTreeRange 24 14 9 48 66 232 233 3 61700083947701050740334598 = true := by decide +kernel
private theorem s88 : checkTreeRange 24 14 9 48 66 233 235 3 61700083947701050740334598 = true := by decide +kernel
private theorem s89 : checkTreeRange 24 14 9 48 66 235 236 3 61700083947701050740334598 = true := by decide +kernel
private theorem s90 : checkTreeRange 24 14 9 48 66 236 240 3 61700083947701050740334598 = true := by decide +kernel
private theorem s91 : checkTreeRange 24 14 9 48 66 240 241 3 61700083947701050740334598 = true := by decide +kernel
private theorem s92 : checkTreeRange 24 14 9 48 66 241 243 3 61700083947701050740334598 = true := by decide +kernel
private theorem s93 : checkTreeRange 24 14 9 48 66 243 247 3 61700083947701050740334598 = true := by decide +kernel
private theorem s94 : checkTreeRange 24 14 9 48 66 247 249 3 61700083947701050740334598 = true := by decide +kernel
private theorem s95 : checkTreeRange 24 14 9 48 66 249 250 3 61700083947701050740334598 = true := by decide +kernel
private theorem s96 : checkTreeRange 24 14 9 48 66 250 251 3 61700083947701050740334598 = true := by decide +kernel
private theorem s97 : checkTreeRange 24 14 9 48 66 251 252 3 61700083947701050740334598 = true := by decide +kernel
private theorem s98 : checkTreeRange 24 14 9 48 66 252 253 3 61700083947701050740334598 = true := by decide +kernel
private theorem s99 : checkTreeRange 24 14 9 48 66 253 254 3 61700083947701050740334598 = true := by decide +kernel

theorem part : CertTreeRange 24 14 9 48 66 3 61700083947701050740334598 0 254 :=
  (.join (.join (.join (.join (.join (.join (.leaf s0) (.join (.leaf s1) (.leaf s2))) (.join (.leaf s3) (.join (.leaf s4) (.leaf s5)))) (.join (.join (.leaf s6) (.join (.leaf s7) (.leaf s8))) (.join (.leaf s9) (.join (.leaf s10) (.leaf s11))))) (.join (.join (.join (.leaf s12) (.join (.leaf s13) (.leaf s14))) (.join (.leaf s15) (.join (.leaf s16) (.leaf s17)))) (.join (.join (.leaf s18) (.join (.leaf s19) (.leaf s20))) (.join (.join (.leaf s21) (.leaf s22)) (.join (.leaf s23) (.leaf s24)))))) (.join (.join (.join (.join (.leaf s25) (.join (.leaf s26) (.leaf s27))) (.join (.leaf s28) (.join (.leaf s29) (.leaf s30)))) (.join (.join (.leaf s31) (.join (.leaf s32) (.leaf s33))) (.join (.leaf s34) (.join (.leaf s35) (.leaf s36))))) (.join (.join (.join (.leaf s37) (.join (.leaf s38) (.leaf s39))) (.join (.leaf s40) (.join (.leaf s41) (.leaf s42)))) (.join (.join (.leaf s43) (.join (.leaf s44) (.leaf s45))) (.join (.join (.leaf s46) (.leaf s47)) (.join (.leaf s48) (.leaf s49))))))) (.join (.join (.join (.join (.join (.leaf s50) (.join (.leaf s51) (.leaf s52))) (.join (.leaf s53) (.join (.leaf s54) (.leaf s55)))) (.join (.join (.leaf s56) (.join (.leaf s57) (.leaf s58))) (.join (.leaf s59) (.join (.leaf s60) (.leaf s61))))) (.join (.join (.join (.leaf s62) (.join (.leaf s63) (.leaf s64))) (.join (.leaf s65) (.join (.leaf s66) (.leaf s67)))) (.join (.join (.leaf s68) (.join (.leaf s69) (.leaf s70))) (.join (.join (.leaf s71) (.leaf s72)) (.join (.leaf s73) (.leaf s74)))))) (.join (.join (.join (.join (.leaf s75) (.join (.leaf s76) (.leaf s77))) (.join (.leaf s78) (.join (.leaf s79) (.leaf s80)))) (.join (.join (.leaf s81) (.join (.leaf s82) (.leaf s83))) (.join (.leaf s84) (.join (.leaf s85) (.leaf s86))))) (.join (.join (.join (.leaf s87) (.join (.leaf s88) (.leaf s89))) (.join (.leaf s90) (.join (.leaf s91) (.leaf s92)))) (.join (.join (.leaf s93) (.join (.leaf s94) (.leaf s95))) (.join (.join (.leaf s96) (.leaf s97)) (.join (.leaf s98) (.leaf s99))))))))

end Collatz.MCycles.M67Cert.C01_000

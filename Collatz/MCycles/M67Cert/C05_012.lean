import Collatz.MCycles.SimdPyramidKernel

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Collatz.MCycles.M67Cert.C05_012

open Collatz.MCycles.SimdPyramidKernel

private theorem s0 : checkTreeRange 27 14 6 46 47 2995 2996 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s1 : checkTreeRange 27 14 6 46 47 2996 2999 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s2 : checkTreeRange 27 14 6 46 47 2999 3000 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s3 : checkTreeRange 27 14 6 46 47 3000 3001 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s4 : checkTreeRange 27 14 6 46 47 3001 3002 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s5 : checkTreeRange 27 14 6 46 47 3002 3008 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s6 : checkTreeRange 27 14 6 46 47 3008 3009 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s7 : checkTreeRange 27 14 6 46 47 3009 3010 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s8 : checkTreeRange 27 14 6 46 47 3010 3011 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s9 : checkTreeRange 27 14 6 46 47 3011 3013 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s10 : checkTreeRange 27 14 6 46 47 3013 3014 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s11 : checkTreeRange 27 14 6 46 47 3014 3016 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s12 : checkTreeRange 27 14 6 46 47 3016 3017 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s13 : checkTreeRange 27 14 6 46 47 3017 3019 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s14 : checkTreeRange 27 14 6 46 47 3019 3024 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s15 : checkTreeRange 27 14 6 46 47 3024 3029 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s16 : checkTreeRange 27 14 6 46 47 3029 3031 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s17 : checkTreeRange 27 14 6 46 47 3031 3032 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s18 : checkTreeRange 27 14 6 46 47 3032 3033 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s19 : checkTreeRange 27 14 6 46 47 3033 3034 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s20 : checkTreeRange 27 14 6 46 47 3034 3035 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s21 : checkTreeRange 27 14 6 46 47 3035 3036 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s22 : checkTreeRange 27 14 6 46 47 3036 3038 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s23 : checkTreeRange 27 14 6 46 47 3038 3039 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s24 : checkTreeRange 27 14 6 46 47 3039 3040 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s25 : checkTreeRange 27 14 6 46 47 3040 3041 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s26 : checkTreeRange 27 14 6 46 47 3041 3042 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s27 : checkTreeRange 27 14 6 46 47 3042 3043 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s28 : checkTreeRange 27 14 6 46 47 3043 3044 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s29 : checkTreeRange 27 14 6 46 47 3044 3045 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s30 : checkTreeRange 27 14 6 46 47 3045 3046 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s31 : checkTreeRange 27 14 6 46 47 3046 3047 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s32 : checkTreeRange 27 14 6 46 47 3047 3048 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s33 : checkTreeRange 27 14 6 46 47 3048 3049 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s34 : checkTreeRange 27 14 6 46 47 3049 3050 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s35 : checkTreeRange 27 14 6 46 47 3050 3051 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s36 : checkTreeRange 27 14 6 46 47 3051 3052 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s37 : checkTreeRange 27 14 6 46 47 3052 3053 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s38 : checkTreeRange 27 14 6 46 47 3053 3054 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s39 : checkTreeRange 27 14 6 46 47 3054 3055 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s40 : checkTreeRange 27 14 6 46 47 3055 3056 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s41 : checkTreeRange 27 14 6 46 47 3056 3057 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s42 : checkTreeRange 27 14 6 46 47 3057 3058 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s43 : checkTreeRange 27 14 6 46 47 3058 3060 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s44 : checkTreeRange 27 14 6 46 47 3060 3061 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s45 : checkTreeRange 27 14 6 46 47 3061 3062 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s46 : checkTreeRange 27 14 6 46 47 3062 3063 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s47 : checkTreeRange 27 14 6 46 47 3063 3064 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s48 : checkTreeRange 27 14 6 46 47 3064 3065 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s49 : checkTreeRange 27 14 6 46 47 3065 3067 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s50 : checkTreeRange 27 14 6 46 47 3067 3068 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s51 : checkTreeRange 27 14 6 46 47 3068 3069 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s52 : checkTreeRange 27 14 6 46 47 3069 3070 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s53 : checkTreeRange 27 14 6 46 47 3070 3071 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s54 : checkTreeRange 27 14 6 46 47 3071 3077 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s55 : checkTreeRange 27 14 6 46 47 3077 3078 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s56 : checkTreeRange 27 14 6 46 47 3078 3079 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s57 : checkTreeRange 27 14 6 46 47 3079 3080 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s58 : checkTreeRange 27 14 6 46 47 3080 3081 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s59 : checkTreeRange 27 14 6 46 47 3081 3082 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s60 : checkTreeRange 27 14 6 46 47 3082 3083 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s61 : checkTreeRange 27 14 6 46 47 3083 3084 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s62 : checkTreeRange 27 14 6 46 47 3084 3086 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s63 : checkTreeRange 27 14 6 46 47 3086 3088 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s64 : checkTreeRange 27 14 6 46 47 3088 3089 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s65 : checkTreeRange 27 14 6 46 47 3089 3090 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s66 : checkTreeRange 27 14 6 46 47 3090 3091 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s67 : checkTreeRange 27 14 6 46 47 3091 3092 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s68 : checkTreeRange 27 14 6 46 47 3092 3093 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s69 : checkTreeRange 27 14 6 46 47 3093 3094 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s70 : checkTreeRange 27 14 6 46 47 3094 3095 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s71 : checkTreeRange 27 14 6 46 47 3095 3096 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s72 : checkTreeRange 27 14 6 46 47 3096 3097 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s73 : checkTreeRange 27 14 6 46 47 3097 3098 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s74 : checkTreeRange 27 14 6 46 47 3098 3099 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s75 : checkTreeRange 27 14 6 46 47 3099 3100 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s76 : checkTreeRange 27 14 6 46 47 3100 3101 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s77 : checkTreeRange 27 14 6 46 47 3101 3102 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s78 : checkTreeRange 27 14 6 46 47 3102 3104 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s79 : checkTreeRange 27 14 6 46 47 3104 3105 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s80 : checkTreeRange 27 14 6 46 47 3105 3106 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s81 : checkTreeRange 27 14 6 46 47 3106 3108 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s82 : checkTreeRange 27 14 6 46 47 3108 3109 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s83 : checkTreeRange 27 14 6 46 47 3109 3110 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s84 : checkTreeRange 27 14 6 46 47 3110 3111 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s85 : checkTreeRange 27 14 6 46 47 3111 3117 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s86 : checkTreeRange 27 14 6 46 47 3117 3118 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s87 : checkTreeRange 27 14 6 46 47 3118 3119 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s88 : checkTreeRange 27 14 6 46 47 3119 3128 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s89 : checkTreeRange 27 14 6 46 47 3128 3129 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s90 : checkTreeRange 27 14 6 46 47 3129 3131 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s91 : checkTreeRange 27 14 6 46 47 3131 3136 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s92 : checkTreeRange 27 14 6 46 47 3136 3137 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s93 : checkTreeRange 27 14 6 46 47 3137 3138 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s94 : checkTreeRange 27 14 6 46 47 3138 3139 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s95 : checkTreeRange 27 14 6 46 47 3139 3140 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s96 : checkTreeRange 27 14 6 46 47 3140 3142 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s97 : checkTreeRange 27 14 6 46 47 3142 3143 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s98 : checkTreeRange 27 14 6 46 47 3143 3145 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s99 : checkTreeRange 27 14 6 46 47 3145 3146 4 62351935074780376487635075367723021 = true := by decide +kernel

theorem part : CertTreeRange 27 14 6 46 47 4 62351935074780376487635075367723021 2995 3146 :=
  (.join (.join (.join (.join (.join (.join (.leaf s0) (.join (.leaf s1) (.leaf s2))) (.join (.leaf s3) (.join (.leaf s4) (.leaf s5)))) (.join (.join (.leaf s6) (.join (.leaf s7) (.leaf s8))) (.join (.leaf s9) (.join (.leaf s10) (.leaf s11))))) (.join (.join (.join (.leaf s12) (.join (.leaf s13) (.leaf s14))) (.join (.leaf s15) (.join (.leaf s16) (.leaf s17)))) (.join (.join (.leaf s18) (.join (.leaf s19) (.leaf s20))) (.join (.join (.leaf s21) (.leaf s22)) (.join (.leaf s23) (.leaf s24)))))) (.join (.join (.join (.join (.leaf s25) (.join (.leaf s26) (.leaf s27))) (.join (.leaf s28) (.join (.leaf s29) (.leaf s30)))) (.join (.join (.leaf s31) (.join (.leaf s32) (.leaf s33))) (.join (.leaf s34) (.join (.leaf s35) (.leaf s36))))) (.join (.join (.join (.leaf s37) (.join (.leaf s38) (.leaf s39))) (.join (.leaf s40) (.join (.leaf s41) (.leaf s42)))) (.join (.join (.leaf s43) (.join (.leaf s44) (.leaf s45))) (.join (.join (.leaf s46) (.leaf s47)) (.join (.leaf s48) (.leaf s49))))))) (.join (.join (.join (.join (.join (.leaf s50) (.join (.leaf s51) (.leaf s52))) (.join (.leaf s53) (.join (.leaf s54) (.leaf s55)))) (.join (.join (.leaf s56) (.join (.leaf s57) (.leaf s58))) (.join (.leaf s59) (.join (.leaf s60) (.leaf s61))))) (.join (.join (.join (.leaf s62) (.join (.leaf s63) (.leaf s64))) (.join (.leaf s65) (.join (.leaf s66) (.leaf s67)))) (.join (.join (.leaf s68) (.join (.leaf s69) (.leaf s70))) (.join (.join (.leaf s71) (.leaf s72)) (.join (.leaf s73) (.leaf s74)))))) (.join (.join (.join (.join (.leaf s75) (.join (.leaf s76) (.leaf s77))) (.join (.leaf s78) (.join (.leaf s79) (.leaf s80)))) (.join (.join (.leaf s81) (.join (.leaf s82) (.leaf s83))) (.join (.leaf s84) (.join (.leaf s85) (.leaf s86))))) (.join (.join (.join (.leaf s87) (.join (.leaf s88) (.leaf s89))) (.join (.leaf s90) (.join (.leaf s91) (.leaf s92)))) (.join (.join (.leaf s93) (.join (.leaf s94) (.leaf s95))) (.join (.join (.leaf s96) (.leaf s97)) (.join (.leaf s98) (.leaf s99))))))))

end Collatz.MCycles.M67Cert.C05_012

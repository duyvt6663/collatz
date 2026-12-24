import Collatz.MCycles.SimdPyramidKernel

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Collatz.MCycles.M67Cert.C05_004

open Collatz.MCycles.SimdPyramidKernel

private theorem s0 : checkTreeRange 27 14 6 46 47 904 913 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s1 : checkTreeRange 27 14 6 46 47 913 914 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s2 : checkTreeRange 27 14 6 46 47 914 915 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s3 : checkTreeRange 27 14 6 46 47 915 916 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s4 : checkTreeRange 27 14 6 46 47 916 917 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s5 : checkTreeRange 27 14 6 46 47 917 918 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s6 : checkTreeRange 27 14 6 46 47 918 919 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s7 : checkTreeRange 27 14 6 46 47 919 922 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s8 : checkTreeRange 27 14 6 46 47 922 924 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s9 : checkTreeRange 27 14 6 46 47 924 927 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s10 : checkTreeRange 27 14 6 46 47 927 928 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s11 : checkTreeRange 27 14 6 46 47 928 931 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s12 : checkTreeRange 27 14 6 46 47 931 932 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s13 : checkTreeRange 27 14 6 46 47 932 933 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s14 : checkTreeRange 27 14 6 46 47 933 934 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s15 : checkTreeRange 27 14 6 46 47 934 935 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s16 : checkTreeRange 27 14 6 46 47 935 942 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s17 : checkTreeRange 27 14 6 46 47 942 952 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s18 : checkTreeRange 27 14 6 46 47 952 953 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s19 : checkTreeRange 27 14 6 46 47 953 954 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s20 : checkTreeRange 27 14 6 46 47 954 960 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s21 : checkTreeRange 27 14 6 46 47 960 961 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s22 : checkTreeRange 27 14 6 46 47 961 962 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s23 : checkTreeRange 27 14 6 46 47 962 963 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s24 : checkTreeRange 27 14 6 46 47 963 965 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s25 : checkTreeRange 27 14 6 46 47 965 966 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s26 : checkTreeRange 27 14 6 46 47 966 967 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s27 : checkTreeRange 27 14 6 46 47 967 968 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s28 : checkTreeRange 27 14 6 46 47 968 970 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s29 : checkTreeRange 27 14 6 46 47 970 971 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s30 : checkTreeRange 27 14 6 46 47 971 972 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s31 : checkTreeRange 27 14 6 46 47 972 973 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s32 : checkTreeRange 27 14 6 46 47 973 974 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s33 : checkTreeRange 27 14 6 46 47 974 975 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s34 : checkTreeRange 27 14 6 46 47 975 976 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s35 : checkTreeRange 27 14 6 46 47 976 977 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s36 : checkTreeRange 27 14 6 46 47 977 978 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s37 : checkTreeRange 27 14 6 46 47 978 979 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s38 : checkTreeRange 27 14 6 46 47 979 980 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s39 : checkTreeRange 27 14 6 46 47 980 981 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s40 : checkTreeRange 27 14 6 46 47 981 982 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s41 : checkTreeRange 27 14 6 46 47 982 983 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s42 : checkTreeRange 27 14 6 46 47 983 984 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s43 : checkTreeRange 27 14 6 46 47 984 985 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s44 : checkTreeRange 27 14 6 46 47 985 986 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s45 : checkTreeRange 27 14 6 46 47 986 987 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s46 : checkTreeRange 27 14 6 46 47 987 988 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s47 : checkTreeRange 27 14 6 46 47 988 989 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s48 : checkTreeRange 27 14 6 46 47 989 990 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s49 : checkTreeRange 27 14 6 46 47 990 991 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s50 : checkTreeRange 27 14 6 46 47 991 992 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s51 : checkTreeRange 27 14 6 46 47 992 993 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s52 : checkTreeRange 27 14 6 46 47 993 994 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s53 : checkTreeRange 27 14 6 46 47 994 995 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s54 : checkTreeRange 27 14 6 46 47 995 996 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s55 : checkTreeRange 27 14 6 46 47 996 998 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s56 : checkTreeRange 27 14 6 46 47 998 1001 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s57 : checkTreeRange 27 14 6 46 47 1001 1002 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s58 : checkTreeRange 27 14 6 46 47 1002 1003 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s59 : checkTreeRange 27 14 6 46 47 1003 1011 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s60 : checkTreeRange 27 14 6 46 47 1011 1013 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s61 : checkTreeRange 27 14 6 46 47 1013 1014 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s62 : checkTreeRange 27 14 6 46 47 1014 1016 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s63 : checkTreeRange 27 14 6 46 47 1016 1017 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s64 : checkTreeRange 27 14 6 46 47 1017 1018 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s65 : checkTreeRange 27 14 6 46 47 1018 1019 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s66 : checkTreeRange 27 14 6 46 47 1019 1020 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s67 : checkTreeRange 27 14 6 46 47 1020 1021 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s68 : checkTreeRange 27 14 6 46 47 1021 1023 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s69 : checkTreeRange 27 14 6 46 47 1023 1064 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s70 : checkTreeRange 27 14 6 46 47 1064 1065 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s71 : checkTreeRange 27 14 6 46 47 1065 1066 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s72 : checkTreeRange 27 14 6 46 47 1066 1076 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s73 : checkTreeRange 27 14 6 46 47 1076 1078 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s74 : checkTreeRange 27 14 6 46 47 1078 1079 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s75 : checkTreeRange 27 14 6 46 47 1079 1080 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s76 : checkTreeRange 27 14 6 46 47 1080 1081 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s77 : checkTreeRange 27 14 6 46 47 1081 1082 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s78 : checkTreeRange 27 14 6 46 47 1082 1083 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s79 : checkTreeRange 27 14 6 46 47 1083 1085 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s80 : checkTreeRange 27 14 6 46 47 1085 1086 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s81 : checkTreeRange 27 14 6 46 47 1086 1087 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s82 : checkTreeRange 27 14 6 46 47 1087 1157 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s83 : checkTreeRange 27 14 6 46 47 1157 1158 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s84 : checkTreeRange 27 14 6 46 47 1158 1159 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s85 : checkTreeRange 27 14 6 46 47 1159 1160 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s86 : checkTreeRange 27 14 6 46 47 1160 1161 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s87 : checkTreeRange 27 14 6 46 47 1161 1162 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s88 : checkTreeRange 27 14 6 46 47 1162 1163 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s89 : checkTreeRange 27 14 6 46 47 1163 1164 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s90 : checkTreeRange 27 14 6 46 47 1164 1166 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s91 : checkTreeRange 27 14 6 46 47 1166 1167 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s92 : checkTreeRange 27 14 6 46 47 1167 1168 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s93 : checkTreeRange 27 14 6 46 47 1168 1169 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s94 : checkTreeRange 27 14 6 46 47 1169 1171 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s95 : checkTreeRange 27 14 6 46 47 1171 1184 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s96 : checkTreeRange 27 14 6 46 47 1184 1185 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s97 : checkTreeRange 27 14 6 46 47 1185 1186 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s98 : checkTreeRange 27 14 6 46 47 1186 1187 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s99 : checkTreeRange 27 14 6 46 47 1187 1188 4 62351935074780376487635075367723021 = true := by decide +kernel

theorem part : CertTreeRange 27 14 6 46 47 4 62351935074780376487635075367723021 904 1188 :=
  (.join (.join (.join (.join (.join (.join (.leaf s0) (.join (.leaf s1) (.leaf s2))) (.join (.leaf s3) (.join (.leaf s4) (.leaf s5)))) (.join (.join (.leaf s6) (.join (.leaf s7) (.leaf s8))) (.join (.leaf s9) (.join (.leaf s10) (.leaf s11))))) (.join (.join (.join (.leaf s12) (.join (.leaf s13) (.leaf s14))) (.join (.leaf s15) (.join (.leaf s16) (.leaf s17)))) (.join (.join (.leaf s18) (.join (.leaf s19) (.leaf s20))) (.join (.join (.leaf s21) (.leaf s22)) (.join (.leaf s23) (.leaf s24)))))) (.join (.join (.join (.join (.leaf s25) (.join (.leaf s26) (.leaf s27))) (.join (.leaf s28) (.join (.leaf s29) (.leaf s30)))) (.join (.join (.leaf s31) (.join (.leaf s32) (.leaf s33))) (.join (.leaf s34) (.join (.leaf s35) (.leaf s36))))) (.join (.join (.join (.leaf s37) (.join (.leaf s38) (.leaf s39))) (.join (.leaf s40) (.join (.leaf s41) (.leaf s42)))) (.join (.join (.leaf s43) (.join (.leaf s44) (.leaf s45))) (.join (.join (.leaf s46) (.leaf s47)) (.join (.leaf s48) (.leaf s49))))))) (.join (.join (.join (.join (.join (.leaf s50) (.join (.leaf s51) (.leaf s52))) (.join (.leaf s53) (.join (.leaf s54) (.leaf s55)))) (.join (.join (.leaf s56) (.join (.leaf s57) (.leaf s58))) (.join (.leaf s59) (.join (.leaf s60) (.leaf s61))))) (.join (.join (.join (.leaf s62) (.join (.leaf s63) (.leaf s64))) (.join (.leaf s65) (.join (.leaf s66) (.leaf s67)))) (.join (.join (.leaf s68) (.join (.leaf s69) (.leaf s70))) (.join (.join (.leaf s71) (.leaf s72)) (.join (.leaf s73) (.leaf s74)))))) (.join (.join (.join (.join (.leaf s75) (.join (.leaf s76) (.leaf s77))) (.join (.leaf s78) (.join (.leaf s79) (.leaf s80)))) (.join (.join (.leaf s81) (.join (.leaf s82) (.leaf s83))) (.join (.leaf s84) (.join (.leaf s85) (.leaf s86))))) (.join (.join (.join (.leaf s87) (.join (.leaf s88) (.leaf s89))) (.join (.leaf s90) (.join (.leaf s91) (.leaf s92)))) (.join (.join (.leaf s93) (.join (.leaf s94) (.leaf s95))) (.join (.join (.leaf s96) (.leaf s97)) (.join (.leaf s98) (.leaf s99))))))))

end Collatz.MCycles.M67Cert.C05_004

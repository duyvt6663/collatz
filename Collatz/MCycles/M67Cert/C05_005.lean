import Collatz.MCycles.SimdPyramidKernel

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Collatz.MCycles.M67Cert.C05_005

open Collatz.MCycles.SimdPyramidKernel

private theorem s0 : checkTreeRange 27 14 6 46 47 1188 1189 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s1 : checkTreeRange 27 14 6 46 47 1189 1190 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s2 : checkTreeRange 27 14 6 46 47 1190 1192 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s3 : checkTreeRange 27 14 6 46 47 1192 1193 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s4 : checkTreeRange 27 14 6 46 47 1193 1194 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s5 : checkTreeRange 27 14 6 46 47 1194 1195 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s6 : checkTreeRange 27 14 6 46 47 1195 1196 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s7 : checkTreeRange 27 14 6 46 47 1196 1197 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s8 : checkTreeRange 27 14 6 46 47 1197 1198 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s9 : checkTreeRange 27 14 6 46 47 1198 1199 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s10 : checkTreeRange 27 14 6 46 47 1199 1201 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s11 : checkTreeRange 27 14 6 46 47 1201 1202 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s12 : checkTreeRange 27 14 6 46 47 1202 1203 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s13 : checkTreeRange 27 14 6 46 47 1203 1208 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s14 : checkTreeRange 27 14 6 46 47 1208 1210 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s15 : checkTreeRange 27 14 6 46 47 1210 1211 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s16 : checkTreeRange 27 14 6 46 47 1211 1212 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s17 : checkTreeRange 27 14 6 46 47 1212 1213 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s18 : checkTreeRange 27 14 6 46 47 1213 1214 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s19 : checkTreeRange 27 14 6 46 47 1214 1215 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s20 : checkTreeRange 27 14 6 46 47 1215 1252 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s21 : checkTreeRange 27 14 6 46 47 1252 1253 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s22 : checkTreeRange 27 14 6 46 47 1253 1254 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s23 : checkTreeRange 27 14 6 46 47 1254 1264 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s24 : checkTreeRange 27 14 6 46 47 1264 1265 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s25 : checkTreeRange 27 14 6 46 47 1265 1267 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s26 : checkTreeRange 27 14 6 46 47 1267 1268 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s27 : checkTreeRange 27 14 6 46 47 1268 1269 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s28 : checkTreeRange 27 14 6 46 47 1269 1270 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s29 : checkTreeRange 27 14 6 46 47 1270 1271 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s30 : checkTreeRange 27 14 6 46 47 1271 1276 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s31 : checkTreeRange 27 14 6 46 47 1276 1278 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s32 : checkTreeRange 27 14 6 46 47 1278 1279 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s33 : checkTreeRange 27 14 6 46 47 1279 1604 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s34 : checkTreeRange 27 14 6 46 47 1604 1605 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s35 : checkTreeRange 27 14 6 46 47 1605 1607 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s36 : checkTreeRange 27 14 6 46 47 1607 1616 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s37 : checkTreeRange 27 14 6 46 47 1616 1617 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s38 : checkTreeRange 27 14 6 46 47 1617 1618 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s39 : checkTreeRange 27 14 6 46 47 1618 1620 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s40 : checkTreeRange 27 14 6 46 47 1620 1621 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s41 : checkTreeRange 27 14 6 46 47 1621 1622 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s42 : checkTreeRange 27 14 6 46 47 1622 1623 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s43 : checkTreeRange 27 14 6 46 47 1623 1629 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s44 : checkTreeRange 27 14 6 46 47 1629 1630 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s45 : checkTreeRange 27 14 6 46 47 1630 1631 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s46 : checkTreeRange 27 14 6 46 47 1631 1708 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s47 : checkTreeRange 27 14 6 46 47 1708 1712 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s48 : checkTreeRange 27 14 6 46 47 1712 1721 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s49 : checkTreeRange 27 14 6 46 47 1721 1722 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s50 : checkTreeRange 27 14 6 46 47 1722 1724 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s51 : checkTreeRange 27 14 6 46 47 1724 1725 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s52 : checkTreeRange 27 14 6 46 47 1725 1726 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s53 : checkTreeRange 27 14 6 46 47 1726 1727 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s54 : checkTreeRange 27 14 6 46 47 1727 1728 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s55 : checkTreeRange 27 14 6 46 47 1728 1729 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s56 : checkTreeRange 27 14 6 46 47 1729 1730 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s57 : checkTreeRange 27 14 6 46 47 1730 1731 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s58 : checkTreeRange 27 14 6 46 47 1731 1732 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s59 : checkTreeRange 27 14 6 46 47 1732 1733 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s60 : checkTreeRange 27 14 6 46 47 1733 1734 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s61 : checkTreeRange 27 14 6 46 47 1734 1735 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s62 : checkTreeRange 27 14 6 46 47 1735 1736 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s63 : checkTreeRange 27 14 6 46 47 1736 1737 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s64 : checkTreeRange 27 14 6 46 47 1737 1738 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s65 : checkTreeRange 27 14 6 46 47 1738 1739 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s66 : checkTreeRange 27 14 6 46 47 1739 1740 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s67 : checkTreeRange 27 14 6 46 47 1740 1741 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s68 : checkTreeRange 27 14 6 46 47 1741 1743 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s69 : checkTreeRange 27 14 6 46 47 1743 1744 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s70 : checkTreeRange 27 14 6 46 47 1744 1745 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s71 : checkTreeRange 27 14 6 46 47 1745 1746 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s72 : checkTreeRange 27 14 6 46 47 1746 1747 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s73 : checkTreeRange 27 14 6 46 47 1747 1749 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s74 : checkTreeRange 27 14 6 46 47 1749 1751 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s75 : checkTreeRange 27 14 6 46 47 1751 1752 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s76 : checkTreeRange 27 14 6 46 47 1752 1754 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s77 : checkTreeRange 27 14 6 46 47 1754 1755 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s78 : checkTreeRange 27 14 6 46 47 1755 1768 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s79 : checkTreeRange 27 14 6 46 47 1768 1769 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s80 : checkTreeRange 27 14 6 46 47 1769 1770 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s81 : checkTreeRange 27 14 6 46 47 1770 1782 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s82 : checkTreeRange 27 14 6 46 47 1782 1784 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s83 : checkTreeRange 27 14 6 46 47 1784 1785 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s84 : checkTreeRange 27 14 6 46 47 1785 1786 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s85 : checkTreeRange 27 14 6 46 47 1786 1787 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s86 : checkTreeRange 27 14 6 46 47 1787 1789 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s87 : checkTreeRange 27 14 6 46 47 1789 1791 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s88 : checkTreeRange 27 14 6 46 47 1791 1796 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s89 : checkTreeRange 27 14 6 46 47 1796 1797 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s90 : checkTreeRange 27 14 6 46 47 1797 1798 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s91 : checkTreeRange 27 14 6 46 47 1798 1808 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s92 : checkTreeRange 27 14 6 46 47 1808 1811 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s93 : checkTreeRange 27 14 6 46 47 1811 1812 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s94 : checkTreeRange 27 14 6 46 47 1812 1813 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s95 : checkTreeRange 27 14 6 46 47 1813 1814 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s96 : checkTreeRange 27 14 6 46 47 1814 1815 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s97 : checkTreeRange 27 14 6 46 47 1815 1822 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s98 : checkTreeRange 27 14 6 46 47 1822 1828 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s99 : checkTreeRange 27 14 6 46 47 1828 1830 4 62351935074780376487635075367723021 = true := by decide +kernel

theorem part : CertTreeRange 27 14 6 46 47 4 62351935074780376487635075367723021 1188 1830 :=
  (.join (.join (.join (.join (.join (.join (.leaf s0) (.join (.leaf s1) (.leaf s2))) (.join (.leaf s3) (.join (.leaf s4) (.leaf s5)))) (.join (.join (.leaf s6) (.join (.leaf s7) (.leaf s8))) (.join (.leaf s9) (.join (.leaf s10) (.leaf s11))))) (.join (.join (.join (.leaf s12) (.join (.leaf s13) (.leaf s14))) (.join (.leaf s15) (.join (.leaf s16) (.leaf s17)))) (.join (.join (.leaf s18) (.join (.leaf s19) (.leaf s20))) (.join (.join (.leaf s21) (.leaf s22)) (.join (.leaf s23) (.leaf s24)))))) (.join (.join (.join (.join (.leaf s25) (.join (.leaf s26) (.leaf s27))) (.join (.leaf s28) (.join (.leaf s29) (.leaf s30)))) (.join (.join (.leaf s31) (.join (.leaf s32) (.leaf s33))) (.join (.leaf s34) (.join (.leaf s35) (.leaf s36))))) (.join (.join (.join (.leaf s37) (.join (.leaf s38) (.leaf s39))) (.join (.leaf s40) (.join (.leaf s41) (.leaf s42)))) (.join (.join (.leaf s43) (.join (.leaf s44) (.leaf s45))) (.join (.join (.leaf s46) (.leaf s47)) (.join (.leaf s48) (.leaf s49))))))) (.join (.join (.join (.join (.join (.leaf s50) (.join (.leaf s51) (.leaf s52))) (.join (.leaf s53) (.join (.leaf s54) (.leaf s55)))) (.join (.join (.leaf s56) (.join (.leaf s57) (.leaf s58))) (.join (.leaf s59) (.join (.leaf s60) (.leaf s61))))) (.join (.join (.join (.leaf s62) (.join (.leaf s63) (.leaf s64))) (.join (.leaf s65) (.join (.leaf s66) (.leaf s67)))) (.join (.join (.leaf s68) (.join (.leaf s69) (.leaf s70))) (.join (.join (.leaf s71) (.leaf s72)) (.join (.leaf s73) (.leaf s74)))))) (.join (.join (.join (.join (.leaf s75) (.join (.leaf s76) (.leaf s77))) (.join (.leaf s78) (.join (.leaf s79) (.leaf s80)))) (.join (.join (.leaf s81) (.join (.leaf s82) (.leaf s83))) (.join (.leaf s84) (.join (.leaf s85) (.leaf s86))))) (.join (.join (.join (.leaf s87) (.join (.leaf s88) (.leaf s89))) (.join (.leaf s90) (.join (.leaf s91) (.leaf s92)))) (.join (.join (.leaf s93) (.join (.leaf s94) (.leaf s95))) (.join (.join (.leaf s96) (.leaf s97)) (.join (.leaf s98) (.leaf s99))))))))

end Collatz.MCycles.M67Cert.C05_005

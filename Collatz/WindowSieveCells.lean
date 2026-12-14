import Collatz.WindowPacked

/-! Backward computations for the predecessor sieve. Each cell is
checked separately by the kernel. See experiments/friends/lean-gridstep/sieve.py
for an independent forward calculation. -/
namespace Collatz.Cycles.Window.Packed

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

abbrev levelB : ℕ := 26142 * 2^60

theorem cellB41 : short (filtered .b) levelB 134839370836 137528045312 1482 = 306566819651 := by
  decide +kernel

theorem cellB40 : short (filtered .b) levelB 132150696360 134839370836 1483 = 306662331213 := by
  decide +kernel

theorem cellB39 : short (filtered .b) levelB 129462021884 132150696360 1481 = 304796151788 := by
  decide +kernel

theorem cellB38 : short (filtered .b) levelB 124498981425 129462021884 1471 = 558268761945 := by
  decide +kernel

theorem cellB37 : short (filtered .b) levelB 121810306949 124498981425 1486 = 305717896444 := by
  decide +kernel

theorem cellB36 : short (filtered .b) levelB 119121632473 121810306949 1486 = 305828990758 := by
  decide +kernel

theorem cellB35 : short (filtered .b) levelB 114158592014 119121632473 1491 = 560496541067 := by
  decide +kernel

theorem cellB34 : short (filtered .b) levelB 111469917538 114158592014 1498 = 306357813784 := by
  decide +kernel

theorem cellB33 : short (filtered .b) levelB 108781243062 111469917538 1498 = 307024610050 := by
  decide +kernel

theorem cellB32 : short (filtered .b) levelB 106092568586 108781243062 1496 = 304553188605 := by
  decide +kernel

theorem cellB31 : short (filtered .b) levelB 101129528127 106092568586 1469 = 559020388678 := by
  decide +kernel

theorem cellB30 : short (filtered .b) levelB 98440853651 101129528127 1483 = 305880124498 := by
  decide +kernel

theorem cellB29 : short (filtered .b) levelB 95752179175 98440853651 1483 = 307010509860 := by
  decide +kernel

theorem cellB28 : short (filtered .b) levelB 90789138716 95752179175 1484 = 562384447680 := by
  decide +kernel

theorem cellB27 : short (filtered .b) levelB 88100464240 90789138716 1505 = 306600900288 := by
  decide +kernel

theorem cellB26 : short (filtered .b) levelB 85411789764 88100464240 1505 = 305572485857 := by
  decide +kernel

theorem cellB25 : short (filtered .b) levelB 82723115288 85411789764 1504 = 305590254784 := by
  decide +kernel

theorem cellB24 : short (filtered .b) levelB 77760074829 82723115288 1448 = 563142847528 := by
  decide +kernel

theorem cellB23 : short (filtered .b) levelB 75071400353 77760074829 1466 = 309256253346 := by
  decide +kernel

theorem cellB22 : short (filtered .b) levelB 72382725877 75071400353 1464 = 307411438133 := by
  decide +kernel

theorem cellB21 : short (filtered .b) levelB 67419685418 72382725877 1459 = 560937462464 := by
  decide +kernel

theorem cellB20 : short (filtered .b) levelB 64731010942 67419685418 1473 = 307389022531 := by
  decide +kernel

theorem cellB19 : short (filtered .b) levelB 62042336466 64731010942 1474 = 306884957130 := by
  decide +kernel

theorem cellB18 : short (filtered .b) levelB 57079296007 62042336466 1479 = 568202054627 := by
  decide +kernel

theorem cellB17 : short (filtered .b) levelB 54390621531 57079296007 1498 = 306842747350 := by
  decide +kernel

theorem cellB16 : short (filtered .b) levelB 51701947055 54390621531 1497 = 307624524533 := by
  decide +kernel

theorem cellB15 : short (filtered .b) levelB 49013272579 51701947055 1496 = 307612957738 := by
  decide +kernel

theorem cellB14 : short (filtered .b) levelB 44050232120 49013272579 1475 = 560082466841 := by
  decide +kernel

theorem cellB13 : short (filtered .b) levelB 41361557644 44050232120 1494 = 306427806909 := by
  decide +kernel

theorem cellB12 : short (filtered .b) levelB 38672883168 41361557644 1494 = 305417520160 := by
  decide +kernel

theorem cellB11 : short (filtered .b) levelB 33709842709 38672883168 1496 = 563336591636 := by
  decide +kernel

theorem cellB10 : short (filtered .b) levelB 31021168233 33709842709 1506 = 306722009224 := by
  decide +kernel

theorem cellB9 : short (filtered .b) levelB 28332493757 31021168233 1511 = 306989192516 := by
  decide +kernel

theorem cellB8 : short (filtered .b) levelB 25643819281 28332493757 1510 = 306456837322 := by
  decide +kernel

theorem cellB7 : short (filtered .b) levelB 20680778822 25643819281 1463 = 565180000649 := by
  decide +kernel

theorem cellB6 : short (filtered .b) levelB 17992104346 20680778822 1477 = 307352887893 := by
  decide +kernel

theorem cellB5 : short (filtered .b) levelB 15303429870 17992104346 1477 = 307341230528 := by
  decide +kernel

theorem cellB4 : short (filtered .b) levelB 10340389411 15303429870 1474 = 561792716943 := by
  decide +kernel

theorem cellB3 : short (filtered .b) levelB 7651714935 10340389411 1497 = 307561533466 := by
  decide +kernel

theorem cellB2 : short (filtered .b) levelB 4963040459 7651714935 1498 = 308780362712 := by
  decide +kernel

theorem cellB1 : short (filtered .b) levelB 2274365983 4963040459 1497 = 307677330442 := by
  decide +kernel

theorem cellB0 : short (filtered .b) levelB 0 2274365983 1486 = 263551362703 := by
  decide +kernel

abbrev levelA : ℕ := 2177 * 2^60

theorem cellA41 : short (filtered .a) levelA 70648708572 72057431991 1661 = 170302600161 := by
  decide +kernel

theorem cellA40 : short (filtered .a) levelA 69239985153 70648708572 1659 = 170161912293 := by
  decide +kernel

theorem cellA39 : short (filtered .a) levelA 67831261734 69239985153 1657 = 169938455598 := by
  decide +kernel

theorem cellA38 : short (filtered .a) levelA 65230890664 67831261734 1647 = 312176597979 := by
  decide +kernel

theorem cellA37 : short (filtered .a) levelA 63822167245 65230890664 1661 = 169941402369 := by
  decide +kernel

theorem cellA36 : short (filtered .a) levelA 62413443826 63822167245 1660 = 169511207247 := by
  decide +kernel

theorem cellA35 : short (filtered .a) levelA 59813072756 62413443826 1660 = 313360325593 := by
  decide +kernel

theorem cellA34 : short (filtered .a) levelA 58404349337 59813072756 1662 = 169452714167 := by
  decide +kernel

theorem cellA33 : short (filtered .a) levelA 56995625918 58404349337 1661 = 169834768902 := by
  decide +kernel

theorem cellA32 : short (filtered .a) levelA 55586902499 56995625918 1659 = 169311648577 := by
  decide +kernel

theorem cellA31 : short (filtered .a) levelA 52986531429 55586902499 1650 = 313722049976 := by
  decide +kernel

theorem cellA30 : short (filtered .a) levelA 51577808010 52986531429 1646 = 169327790741 := by
  decide +kernel

theorem cellA29 : short (filtered .a) levelA 50169084591 51577808010 1645 = 169621213854 := by
  decide +kernel

theorem cellA28 : short (filtered .a) levelA 47568713521 50169084591 1660 = 313578804101 := by
  decide +kernel

theorem cellA27 : short (filtered .a) levelA 46159990102 47568713521 1663 = 170010298411 := by
  decide +kernel

theorem cellA26 : short (filtered .a) levelA 44751266683 46159990102 1662 = 169465445010 := by
  decide +kernel

theorem cellA25 : short (filtered .a) levelA 43342543264 44751266683 1660 = 169706198565 := by
  decide +kernel

theorem cellA24 : short (filtered .a) levelA 40742172194 43342543264 1638 = 314406435427 := by
  decide +kernel

theorem cellA23 : short (filtered .a) levelA 39333448775 40742172194 1629 = 171941189154 := by
  decide +kernel

theorem cellA22 : short (filtered .a) levelA 37924725356 39333448775 1626 = 171104264522 := by
  decide +kernel

theorem cellA21 : short (filtered .a) levelA 35324354286 37924725356 1642 = 314564274404 := by
  decide +kernel

theorem cellA20 : short (filtered .a) levelA 33915630867 35324354286 1633 = 172027757558 := by
  decide +kernel

theorem cellA19 : short (filtered .a) levelA 32506907448 33915630867 1631 = 171085572390 := by
  decide +kernel

theorem cellA18 : short (filtered .a) levelA 29906536378 32506907448 1655 = 315900730744 := by
  decide +kernel

theorem cellA17 : short (filtered .a) levelA 28497812959 29906536378 1646 = 170543900340 := by
  decide +kernel

theorem cellA16 : short (filtered .a) levelA 27089089540 28497812959 1643 = 169808613006 := by
  decide +kernel

theorem cellA15 : short (filtered .a) levelA 25680366121 27089089540 1641 = 170115412557 := by
  decide +kernel

theorem cellA14 : short (filtered .a) levelA 23079995051 25680366121 1650 = 313699180029 := by
  decide +kernel

theorem cellA13 : short (filtered .a) levelA 21671271632 23079995051 1640 = 170071760985 := by
  decide +kernel

theorem cellA12 : short (filtered .a) levelA 20262548213 21671271632 1639 = 170359368591 := by
  decide +kernel

theorem cellA11 : short (filtered .a) levelA 17662177143 20262548213 1661 = 313904541223 := by
  decide +kernel

theorem cellA10 : short (filtered .a) levelA 16253453724 17662177143 1647 = 169564977013 := by
  decide +kernel

theorem cellA9 : short (filtered .a) levelA 14844730305 16253453724 1646 = 170287807442 := by
  decide +kernel

theorem cellA8 : short (filtered .a) levelA 13436006886 14844730305 1643 = 168881868836 := by
  decide +kernel

theorem cellA7 : short (filtered .a) levelA 10835635816 13436006886 1657 = 315621391809 := by
  decide +kernel

theorem cellA6 : short (filtered .a) levelA 9426912397 10835635816 1623 = 170736600942 := by
  decide +kernel

theorem cellA5 : short (filtered .a) levelA 8018188978 9426912397 1621 = 170359332514 := by
  decide +kernel

theorem cellA4 : short (filtered .a) levelA 5417817908 8018188978 1665 = 314656520669 := by
  decide +kernel

theorem cellA3 : short (filtered .a) levelA 4009094489 5417817908 1663 = 171625830104 := by
  decide +kernel

theorem cellA2 : short (filtered .a) levelA 2600371070 4009094489 1662 = 171404394326 := by
  decide +kernel

theorem cellA1 : short (filtered .a) levelA 1191647651 2600371070 1659 = 170738629482 := by
  decide +kernel

theorem cellA0 : short (filtered .a) levelA 0 1191647651 1650 = 146092735651 := by
  decide +kernel

end Collatz.Cycles.Window.Packed

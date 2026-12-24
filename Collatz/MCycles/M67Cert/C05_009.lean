import Collatz.MCycles.SimdPyramidKernel

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Collatz.MCycles.M67Cert.C05_009

open Collatz.MCycles.SimdPyramidKernel

private theorem s0 : checkTreeRange 27 14 6 46 47 2504 2505 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s1 : checkTreeRange 27 14 6 46 47 2505 2506 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s2 : checkTreeRange 27 14 6 46 47 2506 2507 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s3 : checkTreeRange 27 14 6 46 47 2507 2509 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s4 : checkTreeRange 27 14 6 46 47 2509 2510 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s5 : checkTreeRange 27 14 6 46 47 2510 2512 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s6 : checkTreeRange 27 14 6 46 47 2512 2514 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s7 : checkTreeRange 27 14 6 46 47 2514 2515 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s8 : checkTreeRange 27 14 6 46 47 2515 2528 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s9 : checkTreeRange 27 14 6 46 47 2528 2529 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s10 : checkTreeRange 27 14 6 46 47 2529 2530 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s11 : checkTreeRange 27 14 6 46 47 2530 2531 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s12 : checkTreeRange 27 14 6 46 47 2531 2533 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s13 : checkTreeRange 27 14 6 46 47 2533 2534 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s14 : checkTreeRange 27 14 6 46 47 2534 2535 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s15 : checkTreeRange 27 14 6 46 47 2535 2536 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s16 : checkTreeRange 27 14 6 46 47 2536 2537 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s17 : checkTreeRange 27 14 6 46 47 2537 2538 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s18 : checkTreeRange 27 14 6 46 47 2538 2539 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s19 : checkTreeRange 27 14 6 46 47 2539 2540 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s20 : checkTreeRange 27 14 6 46 47 2540 2541 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s21 : checkTreeRange 27 14 6 46 47 2541 2542 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s22 : checkTreeRange 27 14 6 46 47 2542 2543 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s23 : checkTreeRange 27 14 6 46 47 2543 2544 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s24 : checkTreeRange 27 14 6 46 47 2544 2545 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s25 : checkTreeRange 27 14 6 46 47 2545 2547 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s26 : checkTreeRange 27 14 6 46 47 2547 2553 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s27 : checkTreeRange 27 14 6 46 47 2553 2554 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s28 : checkTreeRange 27 14 6 46 47 2554 2556 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s29 : checkTreeRange 27 14 6 46 47 2556 2557 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s30 : checkTreeRange 27 14 6 46 47 2557 2558 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s31 : checkTreeRange 27 14 6 46 47 2558 2559 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s32 : checkTreeRange 27 14 6 46 47 2559 2569 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s33 : checkTreeRange 27 14 6 46 47 2569 2570 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s34 : checkTreeRange 27 14 6 46 47 2570 2571 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s35 : checkTreeRange 27 14 6 46 47 2571 2581 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s36 : checkTreeRange 27 14 6 46 47 2581 2584 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s37 : checkTreeRange 27 14 6 46 47 2584 2585 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s38 : checkTreeRange 27 14 6 46 47 2585 2586 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s39 : checkTreeRange 27 14 6 46 47 2586 2587 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s40 : checkTreeRange 27 14 6 46 47 2587 2588 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s41 : checkTreeRange 27 14 6 46 47 2588 2591 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s42 : checkTreeRange 27 14 6 46 47 2591 2592 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s43 : checkTreeRange 27 14 6 46 47 2592 2593 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s44 : checkTreeRange 27 14 6 46 47 2593 2594 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s45 : checkTreeRange 27 14 6 46 47 2594 2595 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s46 : checkTreeRange 27 14 6 46 47 2595 2596 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s47 : checkTreeRange 27 14 6 46 47 2596 2599 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s48 : checkTreeRange 27 14 6 46 47 2599 2600 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s49 : checkTreeRange 27 14 6 46 47 2600 2601 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s50 : checkTreeRange 27 14 6 46 47 2601 2602 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s51 : checkTreeRange 27 14 6 46 47 2602 2608 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s52 : checkTreeRange 27 14 6 46 47 2608 2609 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s53 : checkTreeRange 27 14 6 46 47 2609 2610 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s54 : checkTreeRange 27 14 6 46 47 2610 2611 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s55 : checkTreeRange 27 14 6 46 47 2611 2612 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s56 : checkTreeRange 27 14 6 46 47 2612 2614 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s57 : checkTreeRange 27 14 6 46 47 2614 2615 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s58 : checkTreeRange 27 14 6 46 47 2615 2616 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s59 : checkTreeRange 27 14 6 46 47 2616 2617 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s60 : checkTreeRange 27 14 6 46 47 2617 2618 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s61 : checkTreeRange 27 14 6 46 47 2618 2619 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s62 : checkTreeRange 27 14 6 46 47 2619 2620 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s63 : checkTreeRange 27 14 6 46 47 2620 2621 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s64 : checkTreeRange 27 14 6 46 47 2621 2622 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s65 : checkTreeRange 27 14 6 46 47 2622 2623 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s66 : checkTreeRange 27 14 6 46 47 2623 2656 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s67 : checkTreeRange 27 14 6 46 47 2656 2658 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s68 : checkTreeRange 27 14 6 46 47 2658 2659 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s69 : checkTreeRange 27 14 6 46 47 2659 2665 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s70 : checkTreeRange 27 14 6 46 47 2665 2666 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s71 : checkTreeRange 27 14 6 46 47 2666 2667 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s72 : checkTreeRange 27 14 6 46 47 2667 2668 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s73 : checkTreeRange 27 14 6 46 47 2668 2669 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s74 : checkTreeRange 27 14 6 46 47 2669 2670 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s75 : checkTreeRange 27 14 6 46 47 2670 2671 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s76 : checkTreeRange 27 14 6 46 47 2671 2676 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s77 : checkTreeRange 27 14 6 46 47 2676 2678 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s78 : checkTreeRange 27 14 6 46 47 2678 2679 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s79 : checkTreeRange 27 14 6 46 47 2679 2688 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s80 : checkTreeRange 27 14 6 46 47 2688 2689 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s81 : checkTreeRange 27 14 6 46 47 2689 2690 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s82 : checkTreeRange 27 14 6 46 47 2690 2704 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s83 : checkTreeRange 27 14 6 46 47 2704 2705 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s84 : checkTreeRange 27 14 6 46 47 2705 2706 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s85 : checkTreeRange 27 14 6 46 47 2706 2707 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s86 : checkTreeRange 27 14 6 46 47 2707 2709 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s87 : checkTreeRange 27 14 6 46 47 2709 2711 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s88 : checkTreeRange 27 14 6 46 47 2711 2714 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s89 : checkTreeRange 27 14 6 46 47 2714 2722 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s90 : checkTreeRange 27 14 6 46 47 2722 2735 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s91 : checkTreeRange 27 14 6 46 47 2735 2736 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s92 : checkTreeRange 27 14 6 46 47 2736 2737 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s93 : checkTreeRange 27 14 6 46 47 2737 2738 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s94 : checkTreeRange 27 14 6 46 47 2738 2739 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s95 : checkTreeRange 27 14 6 46 47 2739 2740 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s96 : checkTreeRange 27 14 6 46 47 2740 2741 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s97 : checkTreeRange 27 14 6 46 47 2741 2742 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s98 : checkTreeRange 27 14 6 46 47 2742 2744 4 62351935074780376487635075367723021 = true := by decide +kernel
private theorem s99 : checkTreeRange 27 14 6 46 47 2744 2747 4 62351935074780376487635075367723021 = true := by decide +kernel

theorem part : CertTreeRange 27 14 6 46 47 4 62351935074780376487635075367723021 2504 2747 :=
  (.join (.join (.join (.join (.join (.join (.leaf s0) (.join (.leaf s1) (.leaf s2))) (.join (.leaf s3) (.join (.leaf s4) (.leaf s5)))) (.join (.join (.leaf s6) (.join (.leaf s7) (.leaf s8))) (.join (.leaf s9) (.join (.leaf s10) (.leaf s11))))) (.join (.join (.join (.leaf s12) (.join (.leaf s13) (.leaf s14))) (.join (.leaf s15) (.join (.leaf s16) (.leaf s17)))) (.join (.join (.leaf s18) (.join (.leaf s19) (.leaf s20))) (.join (.join (.leaf s21) (.leaf s22)) (.join (.leaf s23) (.leaf s24)))))) (.join (.join (.join (.join (.leaf s25) (.join (.leaf s26) (.leaf s27))) (.join (.leaf s28) (.join (.leaf s29) (.leaf s30)))) (.join (.join (.leaf s31) (.join (.leaf s32) (.leaf s33))) (.join (.leaf s34) (.join (.leaf s35) (.leaf s36))))) (.join (.join (.join (.leaf s37) (.join (.leaf s38) (.leaf s39))) (.join (.leaf s40) (.join (.leaf s41) (.leaf s42)))) (.join (.join (.leaf s43) (.join (.leaf s44) (.leaf s45))) (.join (.join (.leaf s46) (.leaf s47)) (.join (.leaf s48) (.leaf s49))))))) (.join (.join (.join (.join (.join (.leaf s50) (.join (.leaf s51) (.leaf s52))) (.join (.leaf s53) (.join (.leaf s54) (.leaf s55)))) (.join (.join (.leaf s56) (.join (.leaf s57) (.leaf s58))) (.join (.leaf s59) (.join (.leaf s60) (.leaf s61))))) (.join (.join (.join (.leaf s62) (.join (.leaf s63) (.leaf s64))) (.join (.leaf s65) (.join (.leaf s66) (.leaf s67)))) (.join (.join (.leaf s68) (.join (.leaf s69) (.leaf s70))) (.join (.join (.leaf s71) (.leaf s72)) (.join (.leaf s73) (.leaf s74)))))) (.join (.join (.join (.join (.leaf s75) (.join (.leaf s76) (.leaf s77))) (.join (.leaf s78) (.join (.leaf s79) (.leaf s80)))) (.join (.join (.leaf s81) (.join (.leaf s82) (.leaf s83))) (.join (.leaf s84) (.join (.leaf s85) (.leaf s86))))) (.join (.join (.join (.leaf s87) (.join (.leaf s88) (.leaf s89))) (.join (.leaf s90) (.join (.leaf s91) (.leaf s92)))) (.join (.join (.leaf s93) (.join (.leaf s94) (.leaf s95))) (.join (.join (.leaf s96) (.leaf s97)) (.join (.leaf s98) (.leaf s99))))))))

end Collatz.MCycles.M67Cert.C05_009

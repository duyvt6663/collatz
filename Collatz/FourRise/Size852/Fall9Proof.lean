import Collatz.FourRise.Size852.Fall2Proof
import Collatz.FourRise.Size852.Fall9Keys1
import Collatz.FourRise.Size852.Fall9Keys2
import Collatz.FourRise.Size852.Fall9Keys3
import Collatz.FourRise.Size852.Fall9Keys4
import Collatz.FourRise.Size852.Fall9Keys5
import Collatz.FourRise.Size852.Fall9Keys6
import Collatz.FourRise.Size852.Fall9Keys7
import Collatz.FourRise.Size852.Fall9Keys8
import Collatz.FourRise.Size852.Fall9Part001
import Collatz.FourRise.Size852.Fall9Part002
import Collatz.FourRise.Size852.Fall9Part003
import Collatz.FourRise.Size852.Fall9Part004
import Collatz.FourRise.Size852.Fall9Part005
import Collatz.FourRise.Size852.Fall9Part006
import Collatz.FourRise.Size852.Fall9Part007
import Collatz.FourRise.Size852.Fall9Part008
import Collatz.FourRise.Size852.Fall9Part009
import Collatz.FourRise.Size852.Fall9Part010
import Collatz.FourRise.Size852.Fall9Part011
import Collatz.FourRise.Size852.Fall9Part012

namespace Collatz.FourRise.Dyadic.Run852.Fall9
open Collatz.FourRise.Dyadic.Run852 Collatz.FourRise.PureKernel Collatz.FourRise.PureBridge

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2000
set_option Elab.async false

theorem directory :
    PureDone (pureCodeChunk pt 1733 872 849 22 1 32) 0 (codeChunkVol 872 32) :=
  (((dir1.append dir2).append (dir3.append dir4)).append ((dir5.append dir6).append (dir7.append dir8)))

theorem coverage :
    PureDone (pureChunk pt 852 879 1733 881 9 25 9 6 22 1 13 16)
      0 (chunkVolMin 852 9 25 13 16) :=
  ((((part1.append part2).append (part3.append part4)).append ((part5.append part6).append (part7.append part8))).append ((part9.append part10).append (part11.append part12)))

theorem limits : Windows.Limits 852 881 9 9 6 :=
  ⟨by decide, by decide, by decide +kernel, by decide⟩

theorem checked : BandMin 13 852 879 1733 881 9 25 9 6 (top.get 1733) :=
  pureFinishMin (rfl : pt.dat.inv = top.inv) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) directory coverage

end Collatz.FourRise.Dyadic.Run852.Fall9

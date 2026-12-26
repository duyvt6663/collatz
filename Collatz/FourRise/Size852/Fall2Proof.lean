import Collatz.FourRise.Size852.Fall585Part057
import Collatz.FourRise.Size852.Fall585Part056
import Collatz.FourRise.Size852.Prefix852
import Collatz.FourRise.PureBridge
import Collatz.FourRise.Size852.Fall2Keys1
import Collatz.FourRise.Size852.Fall2Keys2
import Collatz.FourRise.Size852.Fall2Keys3
import Collatz.FourRise.Size852.Fall2Keys4
import Collatz.FourRise.Size852.Fall2Keys5
import Collatz.FourRise.Size852.Fall2Keys6
import Collatz.FourRise.Size852.Fall2Keys7
import Collatz.FourRise.Size852.Fall2Keys8
import Collatz.FourRise.Size852.Fall2Part001
import Collatz.FourRise.Size852.Fall2Part002
import Collatz.FourRise.Size852.Fall2Part003
import Collatz.FourRise.Size852.Fall2Part004

namespace Collatz.FourRise.Dyadic.Run852.Fall2
open Collatz.FourRise.Dyadic.Run852 Collatz.FourRise.PureKernel Collatz.FourRise.PureBridge

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2000
set_option Elab.async false

theorem directory :
    PureDone (pureCodeChunk pt 1733 875 854 21 0 32) 0 (codeChunkVol 875 32) :=
  (((dir1.append dir2).append (dir3.append dir4)).append ((dir5.append dir6).append (dir7.append dir8)))

theorem coverage :
    PureDone (pureChunk pt 852 879 1733 881 2 9 6 4 21 0 13 16)
      0 (chunkVolMin 852 6 9 13 16) :=
  ((part1.append part2).append (part3.append part4))

theorem limits : Windows.Limits 852 881 2 6 4 :=
  ⟨by decide, by decide, by decide +kernel, by decide⟩

theorem checked : BandMin 13 852 879 1733 881 2 9 6 4 (top.get 1733) :=
  pureFinishMin (rfl : pt.dat.inv = top.inv) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) directory coverage

end Collatz.FourRise.Dyadic.Run852.Fall2

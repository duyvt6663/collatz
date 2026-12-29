import Collatz.FourRise.Size852.Fall58Proof
import Collatz.FourRise.Size852.Fall118Keys1
import Collatz.FourRise.Size852.Fall118Keys2
import Collatz.FourRise.Size852.Fall118Keys3
import Collatz.FourRise.Size852.Fall118Keys4
import Collatz.FourRise.Size852.Fall118Keys5
import Collatz.FourRise.Size852.Fall118Keys6
import Collatz.FourRise.Size852.Fall118Keys7
import Collatz.FourRise.Size852.Fall118Keys8
import Collatz.FourRise.Size852.Fall118Part001
import Collatz.FourRise.Size852.Fall118Part002
import Collatz.FourRise.Size852.Fall118Part003
import Collatz.FourRise.Size852.Fall118Part004
import Collatz.FourRise.Size852.Fall118Part005
import Collatz.FourRise.Size852.Fall118Part006
import Collatz.FourRise.Size852.Fall118Part007
import Collatz.FourRise.Size852.Fall118Part008
import Collatz.FourRise.Size852.Fall118Part009
import Collatz.FourRise.Size852.Fall118Part010
import Collatz.FourRise.Size852.Fall118Part011
import Collatz.FourRise.Size852.Fall118Part012
import Collatz.FourRise.Size852.Fall118Part013
import Collatz.FourRise.Size852.Fall118Part014
import Collatz.FourRise.Size852.Fall118Part015
import Collatz.FourRise.Size852.Fall118Part016
import Collatz.FourRise.Size852.Fall118Part017
import Collatz.FourRise.Size852.Fall118Part018
import Collatz.FourRise.Size852.Fall118Part019
import Collatz.FourRise.Size852.Fall118Part020
import Collatz.FourRise.Size852.Fall118Part021
import Collatz.FourRise.Size852.Fall118Part022
import Collatz.FourRise.Size852.Fall118Part023
import Collatz.FourRise.Size852.Fall118Part024
import Collatz.FourRise.Size852.Fall118Part025
import Collatz.FourRise.Size852.Fall118Part026
import Collatz.FourRise.Size852.Fall118Part027
import Collatz.FourRise.Size852.Fall118Part028
import Collatz.FourRise.Size852.Fall118Part029
import Collatz.FourRise.Size852.Fall118Part030
import Collatz.FourRise.Size852.Fall118Part031
import Collatz.FourRise.Size852.Fall118Part032
import Collatz.FourRise.Size852.Fall118Part033
import Collatz.FourRise.Size852.Fall118Part034
import Collatz.FourRise.Size852.Fall118Part035
import Collatz.FourRise.Size852.Fall118Part036
import Collatz.FourRise.Size852.Fall118Part037
import Collatz.FourRise.Size852.Fall118Part038
import Collatz.FourRise.Size852.Fall118Part039
import Collatz.FourRise.Size852.Fall118Part040
import Collatz.FourRise.Size852.Fall118Part041
import Collatz.FourRise.Size852.Fall118Part042
import Collatz.FourRise.Size852.Fall118Part043
import Collatz.FourRise.Size852.Fall118Part044
import Collatz.FourRise.Size852.Fall118Part045
import Collatz.FourRise.Size852.Fall118Part046
import Collatz.FourRise.Size852.Fall118Part047
import Collatz.FourRise.Size852.Fall118Part048
import Collatz.FourRise.Size852.Fall118Part049
import Collatz.FourRise.Size852.Fall118Part050
import Collatz.FourRise.Size852.Fall118Part051
import Collatz.FourRise.Size852.Fall118Part052
import Collatz.FourRise.Size852.Fall118Part053
import Collatz.FourRise.Size852.Fall118Part054

namespace Collatz.FourRise.Dyadic.Run852.Fall118
open Collatz.FourRise.Dyadic.Run852 Collatz.FourRise.PureKernel Collatz.FourRise.PureBridge

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2000
set_option Elab.async false

theorem directory :
    PureDone (pureCodeChunk pt 1733 807 778 22 7 32) 0 (codeChunkVol 807 32) :=
  (((dir1.append dir2).append (dir3.append dir4)).append ((dir5.append dir6).append (dir7.append dir8)))

theorem coverage :
    PureDone (pureChunk pt 852 879 1733 881 118 212 74 44 22 7 13 16)
      0 (chunkVolMin 852 74 212 13 16) :=
  ((((((part1.append part2).append (part3.append part4)).append ((part5.append part6).append (part7.append part8))).append (((part9.append part10).append (part11.append part12)).append ((part13.append part14).append (part15.append part16)))).append ((((part17.append part18).append (part19.append part20)).append ((part21.append part22).append (part23.append part24))).append (((part25.append part26).append (part27.append part28)).append ((part29.append part30).append (part31.append part32))))).append (((((part33.append part34).append (part35.append part36)).append ((part37.append part38).append (part39.append part40))).append (((part41.append part42).append (part43.append part44)).append ((part45.append part46).append (part47.append part48)))).append (((part49.append part50).append (part51.append part52)).append (part53.append part54))))

theorem limits : Windows.Limits 852 881 118 74 44 :=
  ⟨by decide, by decide, by decide +kernel, by decide⟩

theorem checked : BandMin 13 852 879 1733 881 118 212 74 44 (top.get 1733) :=
  pureFinishMin (rfl : pt.dat.inv = top.inv) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) directory coverage

end Collatz.FourRise.Dyadic.Run852.Fall118

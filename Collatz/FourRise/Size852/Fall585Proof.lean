import Collatz.FourRise.Size852.Fall360Proof
import Collatz.FourRise.Size852.Fall585Keys1
import Collatz.FourRise.Size852.Fall585Keys2
import Collatz.FourRise.Size852.Fall585Keys3
import Collatz.FourRise.Size852.Fall585Keys4
import Collatz.FourRise.Size852.Fall585Keys5
import Collatz.FourRise.Size852.Fall585Keys6
import Collatz.FourRise.Size852.Fall585Keys7
import Collatz.FourRise.Size852.Fall585Keys8
import Collatz.FourRise.Size852.Fall585Part001
import Collatz.FourRise.Size852.Fall585Part002
import Collatz.FourRise.Size852.Fall585Part003
import Collatz.FourRise.Size852.Fall585Part004
import Collatz.FourRise.Size852.Fall585Part005
import Collatz.FourRise.Size852.Fall585Part006
import Collatz.FourRise.Size852.Fall585Part007
import Collatz.FourRise.Size852.Fall585Part008
import Collatz.FourRise.Size852.Fall585Part009
import Collatz.FourRise.Size852.Fall585Part010
import Collatz.FourRise.Size852.Fall585Part011
import Collatz.FourRise.Size852.Fall585Part012
import Collatz.FourRise.Size852.Fall585Part013
import Collatz.FourRise.Size852.Fall585Part014
import Collatz.FourRise.Size852.Fall585Part015
import Collatz.FourRise.Size852.Fall585Part016
import Collatz.FourRise.Size852.Fall585Part017
import Collatz.FourRise.Size852.Fall585Part018
import Collatz.FourRise.Size852.Fall585Part019
import Collatz.FourRise.Size852.Fall585Part020
import Collatz.FourRise.Size852.Fall585Part021
import Collatz.FourRise.Size852.Fall585Part022
import Collatz.FourRise.Size852.Fall585Part023
import Collatz.FourRise.Size852.Fall585Part024
import Collatz.FourRise.Size852.Fall585Part025
import Collatz.FourRise.Size852.Fall585Part026
import Collatz.FourRise.Size852.Fall585Part027
import Collatz.FourRise.Size852.Fall585Part028
import Collatz.FourRise.Size852.Fall585Part029
import Collatz.FourRise.Size852.Fall585Part030
import Collatz.FourRise.Size852.Fall585Part031
import Collatz.FourRise.Size852.Fall585Part032
import Collatz.FourRise.Size852.Fall585Part033
import Collatz.FourRise.Size852.Fall585Part034
import Collatz.FourRise.Size852.Fall585Part035
import Collatz.FourRise.Size852.Fall585Part036
import Collatz.FourRise.Size852.Fall585Part037
import Collatz.FourRise.Size852.Fall585Part038
import Collatz.FourRise.Size852.Fall585Part039
import Collatz.FourRise.Size852.Fall585Part040
import Collatz.FourRise.Size852.Fall585Part041
import Collatz.FourRise.Size852.Fall585Part042
import Collatz.FourRise.Size852.Fall585Part043
import Collatz.FourRise.Size852.Fall585Part044
import Collatz.FourRise.Size852.Fall585Part045
import Collatz.FourRise.Size852.Fall585Part046
import Collatz.FourRise.Size852.Fall585Part047
import Collatz.FourRise.Size852.Fall585Part048
import Collatz.FourRise.Size852.Fall585Part049
import Collatz.FourRise.Size852.Fall585Part050
import Collatz.FourRise.Size852.Fall585Part051
import Collatz.FourRise.Size852.Fall585Part052
import Collatz.FourRise.Size852.Fall585Part053
import Collatz.FourRise.Size852.Fall585Part054
import Collatz.FourRise.Size852.Fall585Part055
import Collatz.FourRise.Size852.Fall585Part056
import Collatz.FourRise.Size852.Fall585Part057

namespace Collatz.FourRise.Dyadic.Run852.Fall585
open Collatz.FourRise.Dyadic.Run852 Collatz.FourRise.PureKernel Collatz.FourRise.PureBridge

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2000
set_option Elab.async false

theorem directory :
    PureDone (pureCodeChunk pt 1733 513 483 22 8 32) 0 (codeChunkVol 513 32) :=
  (((dir1.append dir2).append (dir3.append dir4)).append ((dir5.append dir6).append (dir7.append dir8)))

theorem coverage :
    PureDone (pureChunk pt 852 879 1733 881 585 1200 368 216 22 8 13 16)
      0 (chunkVolMin 852 368 1200 13 16) :=
  ((((((part1.append part2).append (part3.append part4)).append ((part5.append part6).append (part7.append part8))).append (((part9.append part10).append (part11.append part12)).append ((part13.append part14).append (part15.append part16)))).append ((((part17.append part18).append (part19.append part20)).append ((part21.append part22).append (part23.append part24))).append (((part25.append part26).append (part27.append part28)).append ((part29.append part30).append (part31.append part32))))).append (((((part33.append part34).append (part35.append part36)).append ((part37.append part38).append (part39.append part40))).append (((part41.append part42).append (part43.append part44)).append ((part45.append part46).append (part47.append part48)))).append ((((part49.append part50).append (part51.append part52)).append ((part53.append part54).append (part55.append part56))).append part57)))

theorem limits : Windows.Limits 852 881 585 368 216 :=
  ⟨by decide, by decide, by decide +kernel, by decide⟩

theorem checked : BandMin 13 852 879 1733 881 585 1200 368 216 (top.get 1733) :=
  pureFinishMin (rfl : pt.dat.inv = top.inv) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) directory coverage

end Collatz.FourRise.Dyadic.Run852.Fall585

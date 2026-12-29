import Collatz.FourRise.Size852.Fall118Proof
import Collatz.FourRise.Size852.Fall212Keys1
import Collatz.FourRise.Size852.Fall212Keys2
import Collatz.FourRise.Size852.Fall212Keys3
import Collatz.FourRise.Size852.Fall212Keys4
import Collatz.FourRise.Size852.Fall212Keys5
import Collatz.FourRise.Size852.Fall212Keys6
import Collatz.FourRise.Size852.Fall212Keys7
import Collatz.FourRise.Size852.Fall212Keys8
import Collatz.FourRise.Size852.Fall212Part001
import Collatz.FourRise.Size852.Fall212Part002
import Collatz.FourRise.Size852.Fall212Part003
import Collatz.FourRise.Size852.Fall212Part004
import Collatz.FourRise.Size852.Fall212Part005
import Collatz.FourRise.Size852.Fall212Part006
import Collatz.FourRise.Size852.Fall212Part007
import Collatz.FourRise.Size852.Fall212Part008
import Collatz.FourRise.Size852.Fall212Part009
import Collatz.FourRise.Size852.Fall212Part010
import Collatz.FourRise.Size852.Fall212Part011
import Collatz.FourRise.Size852.Fall212Part012
import Collatz.FourRise.Size852.Fall212Part013
import Collatz.FourRise.Size852.Fall212Part014
import Collatz.FourRise.Size852.Fall212Part015
import Collatz.FourRise.Size852.Fall212Part016
import Collatz.FourRise.Size852.Fall212Part017
import Collatz.FourRise.Size852.Fall212Part018
import Collatz.FourRise.Size852.Fall212Part019
import Collatz.FourRise.Size852.Fall212Part020
import Collatz.FourRise.Size852.Fall212Part021
import Collatz.FourRise.Size852.Fall212Part022
import Collatz.FourRise.Size852.Fall212Part023
import Collatz.FourRise.Size852.Fall212Part024
import Collatz.FourRise.Size852.Fall212Part025
import Collatz.FourRise.Size852.Fall212Part026
import Collatz.FourRise.Size852.Fall212Part027
import Collatz.FourRise.Size852.Fall212Part028
import Collatz.FourRise.Size852.Fall212Part029
import Collatz.FourRise.Size852.Fall212Part030
import Collatz.FourRise.Size852.Fall212Part031
import Collatz.FourRise.Size852.Fall212Part032
import Collatz.FourRise.Size852.Fall212Part033
import Collatz.FourRise.Size852.Fall212Part034
import Collatz.FourRise.Size852.Fall212Part035
import Collatz.FourRise.Size852.Fall212Part036
import Collatz.FourRise.Size852.Fall212Part037
import Collatz.FourRise.Size852.Fall212Part038
import Collatz.FourRise.Size852.Fall212Part039
import Collatz.FourRise.Size852.Fall212Part040
import Collatz.FourRise.Size852.Fall212Part041
import Collatz.FourRise.Size852.Fall212Part042
import Collatz.FourRise.Size852.Fall212Part043
import Collatz.FourRise.Size852.Fall212Part044
import Collatz.FourRise.Size852.Fall212Part045
import Collatz.FourRise.Size852.Fall212Part046
import Collatz.FourRise.Size852.Fall212Part047
import Collatz.FourRise.Size852.Fall212Part048
import Collatz.FourRise.Size852.Fall212Part049
import Collatz.FourRise.Size852.Fall212Part050
import Collatz.FourRise.Size852.Fall212Part051
import Collatz.FourRise.Size852.Fall212Part052
import Collatz.FourRise.Size852.Fall212Part053
import Collatz.FourRise.Size852.Fall212Part054
import Collatz.FourRise.Size852.Fall212Part055
import Collatz.FourRise.Size852.Fall212Part056
import Collatz.FourRise.Size852.Fall212Part057
import Collatz.FourRise.Size852.Fall212Part058
import Collatz.FourRise.Size852.Fall212Part059
import Collatz.FourRise.Size852.Fall212Part060
import Collatz.FourRise.Size852.Fall212Part061
import Collatz.FourRise.Size852.Fall212Part062
import Collatz.FourRise.Size852.Fall212Part063
import Collatz.FourRise.Size852.Fall212Part064
import Collatz.FourRise.Size852.Fall212Part065
import Collatz.FourRise.Size852.Fall212Part066
import Collatz.FourRise.Size852.Fall212Part067

namespace Collatz.FourRise.Dyadic.Run852.Fall212
open Collatz.FourRise.Dyadic.Run852 Collatz.FourRise.PureKernel Collatz.FourRise.PureBridge

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2000
set_option Elab.async false

theorem directory :
    PureDone (pureCodeChunk pt 1733 748 718 22 8 32) 0 (codeChunkVol 748 32) :=
  (((dir1.append dir2).append (dir3.append dir4)).append ((dir5.append dir6).append (dir7.append dir8)))

theorem coverage :
    PureDone (pureChunk pt 852 879 1733 881 212 360 133 78 22 8 13 16)
      0 (chunkVolMin 852 133 360 13 16) :=
  (((((((part1.append part2).append (part3.append part4)).append ((part5.append part6).append (part7.append part8))).append (((part9.append part10).append (part11.append part12)).append ((part13.append part14).append (part15.append part16)))).append ((((part17.append part18).append (part19.append part20)).append ((part21.append part22).append (part23.append part24))).append (((part25.append part26).append (part27.append part28)).append ((part29.append part30).append (part31.append part32))))).append (((((part33.append part34).append (part35.append part36)).append ((part37.append part38).append (part39.append part40))).append (((part41.append part42).append (part43.append part44)).append ((part45.append part46).append (part47.append part48)))).append ((((part49.append part50).append (part51.append part52)).append ((part53.append part54).append (part55.append part56))).append (((part57.append part58).append (part59.append part60)).append ((part61.append part62).append (part63.append part64)))))).append ((part65.append part66).append part67))

theorem limits : Windows.Limits 852 881 212 133 78 :=
  ⟨by decide, by decide, by decide +kernel, by decide⟩

theorem checked : BandMin 13 852 879 1733 881 212 360 133 78 (top.get 1733) :=
  pureFinishMin (rfl : pt.dat.inv = top.inv) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) directory coverage

end Collatz.FourRise.Dyadic.Run852.Fall212

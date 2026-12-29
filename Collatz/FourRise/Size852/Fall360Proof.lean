import Collatz.FourRise.Size852.Fall212Proof
import Collatz.FourRise.Size852.Fall360Keys1
import Collatz.FourRise.Size852.Fall360Keys2
import Collatz.FourRise.Size852.Fall360Keys3
import Collatz.FourRise.Size852.Fall360Keys4
import Collatz.FourRise.Size852.Fall360Keys5
import Collatz.FourRise.Size852.Fall360Keys6
import Collatz.FourRise.Size852.Fall360Keys7
import Collatz.FourRise.Size852.Fall360Keys8
import Collatz.FourRise.Size852.Fall360Part001
import Collatz.FourRise.Size852.Fall360Part002
import Collatz.FourRise.Size852.Fall360Part003
import Collatz.FourRise.Size852.Fall360Part004
import Collatz.FourRise.Size852.Fall360Part005
import Collatz.FourRise.Size852.Fall360Part006
import Collatz.FourRise.Size852.Fall360Part007
import Collatz.FourRise.Size852.Fall360Part008
import Collatz.FourRise.Size852.Fall360Part009
import Collatz.FourRise.Size852.Fall360Part010
import Collatz.FourRise.Size852.Fall360Part011
import Collatz.FourRise.Size852.Fall360Part012
import Collatz.FourRise.Size852.Fall360Part013
import Collatz.FourRise.Size852.Fall360Part014
import Collatz.FourRise.Size852.Fall360Part015
import Collatz.FourRise.Size852.Fall360Part016
import Collatz.FourRise.Size852.Fall360Part017
import Collatz.FourRise.Size852.Fall360Part018
import Collatz.FourRise.Size852.Fall360Part019
import Collatz.FourRise.Size852.Fall360Part020
import Collatz.FourRise.Size852.Fall360Part021
import Collatz.FourRise.Size852.Fall360Part022
import Collatz.FourRise.Size852.Fall360Part023
import Collatz.FourRise.Size852.Fall360Part024
import Collatz.FourRise.Size852.Fall360Part025
import Collatz.FourRise.Size852.Fall360Part026
import Collatz.FourRise.Size852.Fall360Part027
import Collatz.FourRise.Size852.Fall360Part028
import Collatz.FourRise.Size852.Fall360Part029
import Collatz.FourRise.Size852.Fall360Part030
import Collatz.FourRise.Size852.Fall360Part031
import Collatz.FourRise.Size852.Fall360Part032
import Collatz.FourRise.Size852.Fall360Part033
import Collatz.FourRise.Size852.Fall360Part034
import Collatz.FourRise.Size852.Fall360Part035
import Collatz.FourRise.Size852.Fall360Part036
import Collatz.FourRise.Size852.Fall360Part037
import Collatz.FourRise.Size852.Fall360Part038
import Collatz.FourRise.Size852.Fall360Part039
import Collatz.FourRise.Size852.Fall360Part040
import Collatz.FourRise.Size852.Fall360Part041
import Collatz.FourRise.Size852.Fall360Part042
import Collatz.FourRise.Size852.Fall360Part043
import Collatz.FourRise.Size852.Fall360Part044
import Collatz.FourRise.Size852.Fall360Part045
import Collatz.FourRise.Size852.Fall360Part046
import Collatz.FourRise.Size852.Fall360Part047
import Collatz.FourRise.Size852.Fall360Part048
import Collatz.FourRise.Size852.Fall360Part049
import Collatz.FourRise.Size852.Fall360Part050
import Collatz.FourRise.Size852.Fall360Part051
import Collatz.FourRise.Size852.Fall360Part052
import Collatz.FourRise.Size852.Fall360Part053
import Collatz.FourRise.Size852.Fall360Part054
import Collatz.FourRise.Size852.Fall360Part055
import Collatz.FourRise.Size852.Fall360Part056
import Collatz.FourRise.Size852.Fall360Part057
import Collatz.FourRise.Size852.Fall360Part058
import Collatz.FourRise.Size852.Fall360Part059
import Collatz.FourRise.Size852.Fall360Part060
import Collatz.FourRise.Size852.Fall360Part061
import Collatz.FourRise.Size852.Fall360Part062
import Collatz.FourRise.Size852.Fall360Part063
import Collatz.FourRise.Size852.Fall360Part064
import Collatz.FourRise.Size852.Fall360Part065
import Collatz.FourRise.Size852.Fall360Part066
import Collatz.FourRise.Size852.Fall360Part067
import Collatz.FourRise.Size852.Fall360Part068
import Collatz.FourRise.Size852.Fall360Part069

namespace Collatz.FourRise.Dyadic.Run852.Fall360
open Collatz.FourRise.Dyadic.Run852 Collatz.FourRise.PureKernel Collatz.FourRise.PureBridge

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2000
set_option Elab.async false

theorem directory :
    PureDone (pureCodeChunk pt 1733 655 625 22 8 32) 0 (codeChunkVol 655 32) :=
  (((dir1.append dir2).append (dir3.append dir4)).append ((dir5.append dir6).append (dir7.append dir8)))

theorem coverage :
    PureDone (pureChunk pt 852 879 1733 881 360 585 226 133 22 8 13 16)
      0 (chunkVolMin 852 226 585 13 16) :=
  (((((((part1.append part2).append (part3.append part4)).append ((part5.append part6).append (part7.append part8))).append (((part9.append part10).append (part11.append part12)).append ((part13.append part14).append (part15.append part16)))).append ((((part17.append part18).append (part19.append part20)).append ((part21.append part22).append (part23.append part24))).append (((part25.append part26).append (part27.append part28)).append ((part29.append part30).append (part31.append part32))))).append (((((part33.append part34).append (part35.append part36)).append ((part37.append part38).append (part39.append part40))).append (((part41.append part42).append (part43.append part44)).append ((part45.append part46).append (part47.append part48)))).append ((((part49.append part50).append (part51.append part52)).append ((part53.append part54).append (part55.append part56))).append (((part57.append part58).append (part59.append part60)).append ((part61.append part62).append (part63.append part64)))))).append (((part65.append part66).append (part67.append part68)).append part69))

theorem limits : Windows.Limits 852 881 360 226 133 :=
  ⟨by decide, by decide, by decide +kernel, by decide⟩

theorem checked : BandMin 13 852 879 1733 881 360 585 226 133 (top.get 1733) :=
  pureFinishMin (rfl : pt.dat.inv = top.inv) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) directory coverage

end Collatz.FourRise.Dyadic.Run852.Fall360

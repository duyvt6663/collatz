import Collatz.FourRise.Attained

/-!
# Explicit four-rise lower bounds at the seven grid points

The recurrence is checked separately on every listed input. Each list
contains distinct inputs. Exhaustiveness of a list of attaining starts
is a separate question.
-/
namespace Collatz.FourRise

set_option exponentiation.threshold 4096
set_option maxHeartbeats 2000000

/-- A lower bound on the number of inputs with exactly B odd steps. -/
def Realized (N B count : ℕ) (inputs : List ℕ) : Prop :=
  inputs.length = count ∧ inputs.Nodup ∧
    ∀ n ∈ inputs, n%2 = 1 ∧ n < 2^N ∧ steps 4 n = B

theorem realized_of_checks {N B count : ℕ} {inputs : List ℕ}
    (len : inputs.length = count) (distinct : inputs.Nodup)
    (ok : inputs.all (fun n =>
      (n%2 == 1) && decide (n < 2^N) && exactSteps 3 B n) = true) :
    Realized N B count inputs := by
  refine ⟨len, distinct, ?_⟩
  intro n hn
  have h := List.all_eq_true.mp ok n hn
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact ⟨h.1.1,h.1.2,exactSteps_sound h.2⟩

theorem Realized.attained {N B count : ℕ} {inputs : List ℕ}
    (h : Realized N B count inputs) (pos : 0 < count) : Attained N B := by
  cases inputs with
  | nil => simp only [Realized, List.length_nil] at h; omega
  | cons n ns => exact ⟨n, h.2.2 n (by simp)⟩

def inputs74 : List ℕ :=
  [16375805296118719578111]

theorem realized74 : Realized 74 89 1 inputs74 :=
  realized_of_checks rfl (by decide +kernel) (by decide +kernel)

theorem attained74 : Attained 74 89 := realized74.attained (by decide)

def inputs78 : List ℕ :=
  [48573709441463278149631,
   97147418882926556299263,
   127669022545889507409919,
   179591521877441053196287,
   255338045091779014819839]

theorem realized78 : Realized 78 91 5 inputs78 :=
  realized_of_checks rfl (by decide +kernel) (by decide +kernel)

theorem attained78 : Attained 78 91 := realized78.attained (by decide)

def inputs125 : List ℕ :=
  [3757504821626415715401429211137703935,
   7515009643252831430802858422275407871]

theorem realized125 : Realized 125 144 2 inputs125 :=
  realized_of_checks rfl (by decide +kernel) (by decide +kernel)

theorem attained125 : Attained 125 144 := realized125.attained (by decide)

def inputs203 : List ℕ :=
  [11228843216472550203303240144200897444121619876978728764440575]

theorem realized203 : Realized 203 223 1 inputs203 :=
  realized_of_checks rfl (by decide +kernel) (by decide +kernel)

theorem attained203 : Attained 203 223 := realized203.attained (by decide)

def inputs333 : List ℕ :=
  [11762677337924370667713312322247899528887689415975738021402055908566422796548899044733962163381600255]

theorem realized333 : Realized 333 354 1 inputs333 :=
  realized_of_checks rfl (by decide +kernel) (by decide +kernel)

theorem attained333 : Attained 333 354 := realized333.attained (by decide)

def inputs532 : List ℕ :=
  [2348966283934967303270062733716828182438043631874543223062183499769697107924919393003382361756288178237555149203023608804030267835159236237957388307885337870335,
   2666671722799025411967446949179031422899092289400789913295974108802250077096720997264407266687718087407251270063458990204914061039876045199618958503783799193599,
   4697932567869934606540125467433656364876087263749086446124366999539394215849838786006764723512576356475110298406047217608060535670318472475914776615770675740671,
   5333343445598050823934893898358062845798184578801579826591948217604500154193441994528814533375436174814502540126917980409828122079752090399237917007567598387199,
   5545266459601457463513015991717734321869607739151189049303777020444208263790898633975405755103813612045201378831213735563495218076628141266224559237664457359359,
   10343748428816937065402122835553951607095277600927134658060286854854847485280986078775595713617934827135523753402908406713278641853124135596374822160496670539775,
   11090532919202914927026031983435468643739215478302378098607554040888416527581797267950811510207627224090402757662427471126990436153256282532449118475328914718719]

theorem realized532 : Realized 532 554 7 inputs532 :=
  realized_of_checks rfl (by decide +kernel) (by decide +kernel)

theorem attained532 : Attained 532 554 := realized532.attained (by decide)

def inputs852 : List ℕ :=
  [7730207381793589034642639661312654152932416387468286849019725649818749186786077549458623858354112702278098669655825712140473474168025651768225333206966707302435723684118095617134940651970713449040511541400148836124770936676152811378474803763352762566311935,
   15460414763587178069285279322625308305864832774936573698039451299637498373572155098917247716708225404556197339311651424280946948336051303536450666413933414604871447368236191234269881303941426898081023082800297672249541873352305622756949607526705525132623871]

theorem realized852 : Realized 852 879 2 inputs852 :=
  realized_of_checks rfl (by decide +kernel) (by decide +kernel)

theorem attained852 : Attained 852 879 := realized852.attained (by decide)

end Collatz.FourRise

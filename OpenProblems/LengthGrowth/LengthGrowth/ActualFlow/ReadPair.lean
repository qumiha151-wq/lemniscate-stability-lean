import LengthGrowth.ActualFlow.ReadPrimitive
import LengthGrowth.ActualFlow.ReadSegment

/-! Reconstruct the zeroth and first jets by integrating from opposite ends.
The right endpoint slope and the left endpoint value then hold identically. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching
open Edge Corrector


def readSlope (L : ℝ) (f : H) (x : ℝ) :=
  readPrimitive f (min x L) - readPrimitive f L

def readValue (L : ℝ) (f : H) (x : ℝ) :=
  ∫ y in (0:ℝ)..x, readSlope L f y

theorem readSlope_cont (L : ℝ) (f : H) : Continuous (readSlope L f) :=
  (read_cont.comp (continuous_const.prodMk (continuous_id'.min continuous_const))).sub
    continuous_const

theorem readValue_deriv (L : ℝ) (f : H) (x : ℝ) :
    HasDerivAt (readValue L f) (readSlope L f x) x := read_ftc (readSlope_cont L f) x

theorem readValue_cont (L : ℝ) (f : H) : Continuous (readValue L f) :=
  continuous_iff_continuousAt.mpr fun x => (readValue_deriv L f x).continuousAt

theorem readSlope_right (L : ℝ) (f : H) : readSlope L f L = 0 := by
  simp [readSlope]

theorem readValue_left (L : ℝ) (f : H) : readValue L f 0 = 0 := by
  simp [readValue]

theorem readSlope_joint {L : ℝ → ℝ} {F : ℝ → H} (hL : Continuous L) (hf : Continuous F) :
    Continuous (fun z : ℝ × ℝ => readSlope (L z.1) (F z.1) z.2) := by
  have hl := hL.comp (continuous_fst (Y := ℝ))
  have h := hf.comp (continuous_fst (Y := ℝ))
  exact (read_cont.comp (h.prodMk (continuous_snd.min hl))).sub (read_cont.comp (h.prodMk hl))

theorem readValue_joint {L : ℝ → ℝ} {F : ℝ → H} (hL : Continuous L) (hf : Continuous F) :
    Continuous (fun z : ℝ × ℝ => readValue (L z.1) (F z.1) z.2) :=
  moving_integral (f := fun t => readSlope (L t) (F t)) (readSlope_joint hL hf)

theorem readSlope_sub (L : ℝ) (f g : H) :
    readSlope L (f-g) = readSlope L f - readSlope L g := by
  funext x
  simp only [Pi.sub_apply,readSlope,read_sub]
  ring

theorem readValue_sub (L : ℝ) (f g : H) :
    readValue L (f-g) = readValue L f - readValue L g := by
  funext x
  rw [Pi.sub_apply,readValue,readSlope_sub,readValue,readValue]
  exact intervalIntegral.integral_sub ((readSlope_cont L f).intervalIntegrable 0 x)
    ((readSlope_cont L g).intervalIntegrable 0 x)

theorem read_pair {L : ℝ} {p q r : ℝ → ℂ} {f : H}
    (h₀ : Segment L p q) (h₁ : Segment L q r) (hp : p 0 = 0) (hq : q L = 0)
    (hr : ∀ᵐ x ∂endMeasure L, r x = f x) :
    ∀ x ∈ Icc 0 L, readValue L f x = (p x).re ∧ readSlope L f x = (q x).re := by
  have he (x : ℝ) (hx : x ∈ Icc 0 L) : readSlope L f x = (q x).re := by
    rw [readSlope,min_eq_left hx.2,readPrimitive,readPrimitive,max_eq_left hx.1,
      max_eq_left (hx.1.trans hx.2)]
    exact (h₁.right_real hq hr hx).symm
  exact fun _ hx => ⟨(h₀.left_real hp he hx).symm,he _ hx⟩


end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.read_pair
#print axioms LengthGrowth.RotatingFront.Rows.Join.readValue_joint

import Migration.Carrier.MovingFrame.TimeReadout

/-! # Equivalence of the coefficient equation and the physical integral equation -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace MovingFrame

open Frequency Evolution Macro
variable {a b d : ℝ} {w : ℤ → ℂ} {p k r : ℕ}

variable (l : a ≤ b) {f g : ContinuousData a b}

def Motion (p : ℕ) (f g : ContinuousData a b) :=
  ∀ i, Evolves (raw p i f) (incl a b (get i g))

def Integrated (l : a ≤ b) (p : ℕ) (f g : ContinuousData a b) :=
  ∀ e (v : Icc a b) x, val l p 0 f e v x - val l p 0 f e a x =
    ∫ s in a..(v:ℝ), val l 0 0 g e s x

theorem Motion.integrated (h : Motion p f g) : Integrated l p f g := by
  intro e v x
  apply ((val_base l p f e v x).sub (val_base l p f e a x)).unique
  apply (time_sum l 0 g e v x).congr_fun
  intro n
  rw [← sub_mul]
  congr 1
  let u : Icc a b := ⟨a,left_mem_Icc.mpr l⟩
  have z : cumulative u (incl a b (get (e,n) g)) = 0 := by
    rw [cumulative_incl (fun t => (liftPath_eq l _ t).symm)]
    exact intervalIntegral.integral_same
  change liftPath l (raw p (e,n) f) v - liftPath l (raw p (e,n) f) u = _
  rw [liftPath_eq,liftPath_eq,h _ v u,z,sub_zero]
  rw [MovingFrame.integrated,raw_zero]

theorem Integrated.motion (h : Integrated l p f g) : Motion p f g := by
  rintro ⟨e,n⟩ v z
  have w (t : Icc a b) : raw p (e,n) f t - raw p (e,n) f ⟨a,left_mem_Icc.mpr l⟩ =
      cumulative t (incl a b (get (e,n) g)) := by
    rw [← read_difference l p f e]
    have q := funext (h e t)
    change cf 0 (fun x => val l p 0 f e t x - val l p 0 f e a x) n = _
    rw [q,read_time,integrated,raw_zero]
  rw [← w v,← w z,sub_sub_sub_cancel_right]

end MovingFrame

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.MovingFrame.Motion.integrated
#print axioms MigrationGeometry.Carrier.MovingFrame.Integrated.motion

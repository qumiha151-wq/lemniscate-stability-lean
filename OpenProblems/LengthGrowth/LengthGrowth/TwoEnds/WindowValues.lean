import LengthGrowth.TwoEnds.SideEquation

/-! # Local equalities on the interior of a moving interval -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows

open Edge
variable {x y : Jet} {a : Profile} {K : E →L[ℂ] H} {J : D →L[ℂ] H}

variable {η : ℝ}

open Join
variable {L : ℝ → ℝ} {w l : ℝ}

variable {M : ArmModel a}
variable (P : SideWindows l w) (p : Time Free) (q : Time H) (u : Time E) (v : Time H)

def Within (L : ℝ → ℝ) (F : Forcing) (f : ℝ → ℝ → ℂ) : Prop :=
  ∀ᵐ t ∂half, ∀ᵐ x ∂half, x < L t → F t x = f t x

variable {F G : Forcing} {f g : ℝ → ℝ → ℂ}

theorem within_read (h : Reads F f) (L : ℝ → ℝ) : Within L F f := by
  filter_upwards [h] with t ht
  filter_upwards [ht] with x hx _
  exact hx

theorem within_mirror (h : Reads F f) (R : Reflect L) :
    Within L (R.T F) (fun t x => f t (L t-x)) := by
  filter_upwards [h.reflect R] with t ht
  filter_upwards [ht] with x hx p
  rw [hx,if_pos p]

theorem Within.add (h : Within L F f) (k : Within L G g) :
    Within L (F+G) (fun t x => f t x + g t x) := by
  filter_upwards [h,k,Lp.coeFn_add F G] with t a b d
  filter_upwards [a,b,Lp.coeFn_add (F t) (G t)] with x u z e hx
  rw [d,Pi.add_apply,e,Pi.add_apply,u hx,z hx]

theorem Within.observe_eq (h : Within L F f) (R : Reflect L) (e : observe R F = observe R G) :
    ∀ᵐ t ∂half, ∀ᵐ x ∂half, x < L t → (f t x).re = (G t x).re := by
  have k := observe_ae R F
  rw [e] at k
  filter_upwards [h,k,observe_ae R G] with t a b c
  filter_upwards [a,b,c] with x u j z hx
  rw [if_pos hx,u hx] at j
  rw [if_pos hx] at z
  exact Complex.ofReal_injective (j.symm.trans z)

theorem read_product {b : ℝ → ℝ → ℝ} {C : ℝ} (d : Mult b C) (h : Reads F f) :
    Reads (d.T F) (fun t x => (b t x : ℂ) * f t x) := by
  filter_upwards [h,d.formula F] with t v ht
  filter_upwards [v,ht] with x a z
  rw [z,a]

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.within_mirror
#print axioms LengthGrowth.TwoEnds.Within.add
#print axioms LengthGrowth.TwoEnds.Within.observe_eq
#print axioms LengthGrowth.TwoEnds.read_product

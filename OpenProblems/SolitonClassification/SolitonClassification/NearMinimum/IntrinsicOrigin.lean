import SolitonClassification.NearMinimum.Exhaustion
import SolitonClassification.Spiral.RotatingExpanders

/-! # Identification of central marks under similarities -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace NearMinimum

section
open Excess Excess.Local Excess.Winding Spiral
namespace Radial
variable {p : Profile} {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ} {y u j : ℕ → ℝ}
variable {x s t a b e R M ε C q σ τ : ℝ} {v : Vector4}
variable {w : Vector4} {f z₀ : ℕ → ℝ} {N : ℕ → ℕ} {n : ℕ}
variable {z : Profile} {δ r l y₀ s' t' : ℝ} {m : ℕ}
namespace Intrinsic
open ClosedSimilarity.Limits.Selected.Family.Mirror (Change MapsImage sense lifted companion)

def Small (p : Profile) (x : ℝ) :=
  p.orbit.G x=0 ∧ |p.c.k x|≤1 ∧ |p.c.v x|≤1 ∧ |p.orbit.F x|≤1

theorem small (i : NearMinimum.Mark p x) (j : nearMark p x 1) : Small p x := by
  have h := pi_norm_le_iff_of_nonneg zero_le_one |>.mp j.2.1.le
  have m (r : Fin 4) := h r
  simp only [Real.norm_eq_abs] at m
  refine ⟨i.2,m 0,m 1,?_⟩
  rw [←abs_neg]
  exact m 2

theorem size (u : p.a^2+p.b^2=1) (i : Small p x) :
    ‖p.X x‖≤1 ∧ Radius.stress p.c x≤2 := by
  have d : ‖p.D‖=1 := by
    rw [Complex.norm_def,Complex.normSq_apply]
    simp [Profile.D]
    rw [←sq,←sq,u]
  have a := load_size p x
  change ‖(p.orbit.G x:ℂ)+↑(-p.orbit.F x)*Complex.I‖=_ at a
  rw [i.1,Complex.ofReal_zero,zero_add,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
    Real.norm_eq_abs,abs_neg,d,one_mul] at a
  refine ⟨a.ge.trans i.2.2.2,?_⟩
  have h := pow_le_pow_left₀ (abs_nonneg _) i.2.1 2
  have k := pow_le_pow_left₀ (abs_nonneg _) i.2.2.1 2
  rw [sq_abs] at h k
  rw [Radius.stress,Real.sqrt_le_iff]
  exact ⟨by norm_num,by linarith only [k,pow_le_pow_left₀ (sq_nonneg _) h 2]⟩

def Unique (p : Profile) :=
  (∀ x, NearMinimum.Mark p x → Small p x) ∧
    ∀ x y, NearMinimum.Mark p x → Small p y →
      ∀ t, NearMinimum.jet p (x+t)=NearMinimum.jet p (y+t)

theorem shifted (p : Profile) (s : ℝ) :
    ∃ x∈Ico p.o (p.o+p.c.period), ∀ t, NearMinimum.jet p (s+t)=NearMinimum.jet p (x+t) := by
  let f := fun s t => NearMinimum.jet p (s+t)
  have i : Function.Periodic f p.c.period := by
    intro s
    funext t
    unfold f
    rw [add_right_comm,jet_periodic]
  obtain ⟨x,h,k⟩ := i.exists_mem_Ico p.c.period_pos s p.o
  exact ⟨x,h,congrFun k⟩

theorem transport (h : Small p s) (k : NearMinimum.jet p s=NearMinimum.jet p x) : Small p x := by
  have a : p.orbit.G s=p.orbit.G x := congrFun k 3
  have b : p.c.k s=p.c.k x := congrFun k 0
  have c : p.c.v s=p.c.v x := congrFun k 1
  have d : -p.orbit.F s= -p.orbit.F x := congrFun k 2
  rw [Small,←a,←b,←c,←neg_inj.mp d]
  exact h

end Intrinsic
end Radial

end

/-! ## All small central zeros agree up to translation of the full jet -/

section
open Excess Excess.Local Excess.Winding Spiral
namespace Radial
variable {p : Profile} {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ} {y u j : ℕ → ℝ}
variable {x s t a b e R M ε C q σ τ : ℝ} {v : Vector4}
variable {w : Vector4} {f z₀ : ℕ → ℝ} {N : ℕ → ℕ} {n : ℕ}
variable {z : Profile} {δ r l y₀ s' t' : ℝ} {m : ℕ}
namespace Intrinsic
open ClosedSimilarity.Limits.Selected.Family.Mirror (Change MapsImage sense lifted companion)

theorem unique_aux (g : Vanishing P) (h : Short P Y W) :
    ∀ᶠ n in atTop, (P n).a^2+(P n).b^2=1 → Unique (P n) := by
  obtain ⟨C,b⟩ := g.critical.narrow.exists
  have l : Tendsto (fun n => raise (P n)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<2/3)).comp g.high
  filter_upwards [location g zero_lt_one,only_mark g,b,l.eventually (eventually_gt_atTop 2),
    small_center g h b 1] with n i w k t f u
  refine ⟨fun x e => small e (i x e),?_⟩
  intro x y j v
  obtain ⟨r,a,o⟩ := shifted (P n) y
  have e := o 0
  rw [add_zero,add_zero] at e
  have z := transport v e
  obtain ⟨c,d⟩ := size u z
  have r₀ := low_return k a (d.trans_lt t)
  have p : NearMinimum.Mark (P n) r := by
    refine ⟨core_of_slow (f _ r₀ ?_),z.1⟩
    change ‖(P n).X ((P n).arcAt _)/((P n).A:ℂ)‖≤_
    rw [inverse,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (P n).Ap]
    exact div_le_div_of_nonneg_right c (P n).Ap.le
  rw [w.unique j p]
  exact fun t => (o t).symm

theorem unique (g : Vanishing P) :
    ∀ᶠ n in atTop, (P n).a^2+(P n).b^2=1 → Unique (P n) :=
  by_short (Q:=fun p => p.a^2+p.b^2=1 → Unique p) g unique_aux

end Intrinsic
end Radial

end

/-! ## The generator scale and the small mark under a change of parameter -/

section
open Excess Excess.Local Excess.Winding Spiral
namespace Radial
variable {p : Profile} {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ} {y u j : ℕ → ℝ}
variable {x s t a b e R M ε C q σ τ : ℝ} {v : Vector4}
variable {w : Vector4} {f z₀ : ℕ → ℝ} {N : ℕ → ℕ} {n : ℕ}
variable {z : Profile} {δ r l y₀ s' t' : ℝ} {m : ℕ}
namespace Intrinsic
open ClosedSimilarity.Limits.Selected.Family.Mirror (Change MapsImage sense lifted companion)

theorem unit_scale (h : Change p z δ s r) (a : p.a^2+p.b^2=1) (b : z.a^2+z.b^2=1) :
    |r|=1 := by
  have d : δ^2=1 := sq_eq_one_iff.mpr h.sign
  rw [h.dilation,h.rotation,mul_pow,mul_pow,mul_pow,d,mul_one,←mul_add,a,mul_one] at b
  have f := (pow_left_inj₀ (by positivity : 0≤r^4) zero_le_one (by decide : (2:ℕ)≠0)).mp
    (b.trans (one_pow 2).symm)
  exact h.same_scale (by rw [h.dilation,f,one_mul])

theorem pull (h : Change p z δ s r) (a : |r|=1) (i : Small z y₀) :
    Small p (s+r*y₀) := by
  have d : |δ|=1 := by rcases h.sign with k|k <;> simp [k]
  have v := i.1
  change Selected.Family.Mirror.companion z y₀=0 at v
  rw [h.along] at v
  refine ⟨(mul_eq_zero.mp v).resolve_left (pow_ne_zero _ h.rate),?_⟩
  have w := i.2
  rw [h.law,h.slope,z.orbit_force,h.force] at w
  rw [p.orbit_force]
  simpa only [abs_mul,abs_pow,a,d,one_pow,one_mul] using w

def Aligned (p z : Profile) (δ x y r : ℝ) :=
  (∀ t, z.c.k (y+t) = r*(δ*p.c.k (x+r*t))) ∧
  (∀ e t, coord (scaled z y e t)=δ*coord (scaled p x (r*e) t))

theorem align (h : Change p z δ s r) (a : |r|=1) (u : Unique p) (v : Unique z)
    (i : NearMinimum.Mark p x) (k : NearMinimum.Mark z y₀) : Aligned p z δ x y₀ r := by
  have m := u.2 _ _ i (pull h a (v.1 _ k))
  constructor
  · intro t
    have e : p.c.k (x+r*t)=p.c.k (s+r*y₀+r*t) := congrFun (m (r*t)) 0
    rw [h.law,e,mul_add,add_assoc]
  intro e t
  unfold scaled base
  rw [m]
  simp [coord,rescale,jet_eq,Profile.orbit_force,h.law,h.slope,h.force]
  ring_nf

end Intrinsic
end Radial

end

end NearMinimum

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.Intrinsic.size
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.Intrinsic.shifted
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.Intrinsic.unique
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.Intrinsic.unit_scale
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.Intrinsic.align

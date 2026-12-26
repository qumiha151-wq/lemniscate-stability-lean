import SolitonClassification.NearMinimum.CentralOrigin

/-! # The first sections select exactly twice the half-cycle index -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace NearMinimum

section
namespace Pure
open Ray
variable {L a m q c δ H : ℝ} {n : ℕ}

variable {R S U B K β C s t x y r u d : ℝ} {f : Shot}

namespace Branch
variable (p : Branch L q c)
open Radial
variable {e : ℝ}

theorem G (s : ℝ) : p.profile.orbit.G s=p.z.x.G s := by
  change 1*p.curve.tangentSupport s-0*p.curve.normalSupport s=_
  rw [one_mul,zero_mul,sub_zero,(p.supports s).2]

theorem F (s : ℝ) : p.profile.orbit.F s=p.z.x.F s := by
  rw [Profile.orbit_force]
  change p.z.x.F s-p.z.x.k s^3/2+p.z.x.k s^3/2=_
  ring

theorem origin :
    p.profile.orbit.G 0=0 ∧ ‖p.profile.X 0‖≤max 1 (initialCost L) ∧
    Radius.stress p.profile.c 0≤max 1 (initialCost L) := by
  refine ⟨(p.G 0).trans p.z.x.G0,?_,p.center_low.trans (le_max_right _ _)⟩
  rw [p.position,Shot.X,norm_mul,Shot.norm_T,mul_one,p.z.x.G0,Complex.ofReal_zero,
    zero_sub,norm_neg,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  exact p.z.passage.initial.trans (le_max_left _ _)

def radial (s : ℝ) :=
  shrink s*p.z.x.k s+shrink s^2*p.z.x.v s+shrink s^3*p.z.x.F s

theorem cut_formula (h : Pinned p.profile x) (i : e^2=1) (s : ℝ) :
    coord (scaled p.profile x e s)=e*p.radial s := by
  rw [scaled,base,h,jet_eq,p.F]
  change coord (Excess.rescale (e*shrink s)
    ![p.z.x.k (e*s),p.z.x.v (e*s),-p.z.x.F (e*s),p.profile.orbit.G (e*s)])=_
  have w := p.z.x.mirror p.z.x.v0 p.z.x.G0 s
  simp only [mul_zero,zero_sub] at w
  rcases sq_eq_one_iff.mp i with rfl|rfl <;>
    simp [coord,Excess.rescale,radial,w.1,w.2.1,w.2.2.1]
  ring

end Branch
end Pure

end

/-! ## Compare the two radial scalings at the marked tip -/

section
namespace Pure
open Ray
variable {L a m q c δ H : ℝ} {n : ℕ}

variable {R S U B K β C s t x y r u d : ℝ} {f : Shot}

namespace Branch
variable (p : Branch L q c)
open Radial
variable {e : ℝ}

theorem adjust {r : ℝ} (j : 0<r) :
    p.radial (r^3) = (r*shrink (r^3))*(p.z.x.jet r).a+
      (r*shrink (r^3))^2*(p.z.x.jet r).b+(r*shrink (r^3))^3*(p.z.x.jet r).c := by
  simp only [radial,Shot.jet]
  field_simp

theorem fraction {r : ℝ} (i : 1≤r) :
    r*shrink (r^3)∈Icc (1/2) 1 := by
  have j := zero_lt_one.trans_le i
  have a := shrink_pos (show 0≤r^3 by positivity)
  have b := one_le_pow₀ (n:=3) i
  constructor
  · apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ)≠0) (by positivity)
    rw [mul_pow,Radial.cube (by positivity),←div_eq_mul_inv,le_div_iff₀ (by positivity)]
    linarith only [b]
  apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ)≠0) zero_le_one
  rw [mul_pow,Radial.cube (by positivity),←div_eq_mul_inv,div_le_iff₀ (by positivity),one_pow]
  linarith

theorem tip_size : q/8≤p.radial (p.z.R^3) := by
  have m := p.z.passage.mark
  have j := m.inlet m.tip
  have y := (fraction p.z.passage.one).1
  have v := m.positive
  have b : 0≤p.z.R*shrink (p.z.R^3) := le_trans (by norm_num) y
  have a := mul_le_mul y j.a.1 (by positivity) b
  have d := mul_le_mul (pow_le_pow_left₀ (by norm_num) y 2) j.b.1 (by positivity) (sq_nonneg _)
  have l := mul_le_mul (pow_le_pow_left₀ (by norm_num) y 3) j.c.1 (by positivity) (by positivity)
  rw [p.adjust p.z.pos]
  linarith only [a,d,l,v]

end Branch
end Pure

end

/-! ## A zero in the strip forces all earlier jets to be small -/

section
namespace Pure
open Ray
variable {L a m q c δ H : ℝ} {n : ℕ}

variable {R S U B K β C s t x y r u d : ℝ} {f : Shot}

namespace Branch
variable (p : Branch L q c)
open Radial
variable {e : ℝ}

theorem before_zero {r t : ℝ} (i : r∈Icc L t) (j : t≤p.z.R)
    (k : p.z.x.k (t^3)=0) : (p.z.x.jet r).E≤q^2/10000 := by
  have h := p.z.passage.mark.toStrip
  have m : 0≤r := by linarith only [h.start,i.1]
  have a := h.deviation (show t∈Icc L p.z.R from ⟨i.1.trans i.2,j⟩)
  have b := (p.z.x.jet t).deviations.1
  have c : (p.z.x.jet t).a=0 := by simp [Shot.jet,k]
  rw [c,mul_zero,zero_sub,neg_sq,←Jet.A] at b
  have u : (p.z.x.jet t).P≤3*q^2/10^6 := by
    unfold Jet.P
    linarith only [a,b,(p.z.x.jet t).Z0,sq_nonneg q]
  have d := (h.restrict ⟨i.1.trans i.2,j⟩).backward i
  have e := (mul_le_mul_of_nonneg_right u (sq_nonneg (Ray.fade r t))).trans
    (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (Ray.fade_pos _ _).le (Ray.fade_le m i.2)))
  have l := d.trans e
  unfold Jet.P at l
  have f := h.deviation (show r∈Icc L p.z.R from ⟨i.1,i.2.trans j⟩)
  unfold Jet.E
  linarith only [f,l,sq_nonneg q]

theorem before_size {r t : ℝ} (i : r∈Icc L t) (j : t≤p.z.R)
    (k : p.z.x.k (t^3)=0) : |p.radial (r^3)|<q/8 := by
  have a := p.z.passage.mark
  have h := p.before_zero i j k
  have m := a.positive
  have b : 1≤r := by linarith only [a.start,i.1]
  have c := fraction b
  have d : 0≤r*shrink (r^3) := le_trans (by norm_num) c.1
  have w (x : ℝ) (l : x^2≤(p.z.x.jet r).E) (n : ℕ) :
      |(r*shrink (r^3))^n*x|≤q/100 := by
    rw [abs_mul,abs_of_nonneg (pow_nonneg d n)]
    apply (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ d c.2)).trans
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (by positivity)
    rw [sq_abs]
    exact (l.trans h).trans_eq (by ring)
  have v := (p.z.x.jet r).parts
  have y := w _ v.1 1
  rw [pow_one] at y
  rw [p.adjust (zero_lt_one.trans_le b)]
  exact (abs_add_le _ _).trans_lt ((add_le_add
    ((abs_add_le _ _).trans (add_le_add y (w _ v.2.1 2))) (w _ v.2.2 3)).trans_lt
      (by linarith only [m]))

end Branch
end Pure

end

/-! ## The first sections and the constructed sections enclose no additional zeros -/

section
namespace Pure
open Ray
variable {L a m q c δ H : ℝ} {n : ℕ}

variable {R S U B K β C s t x y r u d : ℝ} {f : Shot}

namespace Branch
variable (p : Branch L q c)
open Radial
variable {e : ℝ}

theorem cube_root {x : ℝ} (i : 0≤x) : ∃ r : ℝ, 0≤r ∧ r^3=x :=
  ⟨x^((↑(3:ℕ):ℝ)⁻¹),Real.rpow_nonneg i _,Real.rpow_inv_natCast_pow i (by decide)⟩

theorem root_le {r t : ℝ} (i : r^3≤t^3) (j : 0≤t) : r≤t :=
  le_of_pow_le_pow_left₀ (by decide : (3:ℕ)≠0) j i

theorem bridge (h : Pinned p.profile x) (i : e^2=1)
    (l : L^3≤s) (k : Cut p.profile x e (q/8) s) :
    s≤p.z.R^3 ∧ ∀ t∈Icc s (p.z.R^3), p.z.x.k t≠0 := by
  have a (t : ℝ) : |coord (scaled p.profile x e t)|=|p.radial t| := by
    rw [p.cut_formula h i,abs_mul,←Real.sqrt_sq_eq_abs e,i,Real.sqrt_one,one_mul]
  have r := p.z.pos
  constructor
  · apply earlier_cut k (by positivity)
    rw [a]
    exact p.tip_size.trans (le_abs_self _)
  intro t j z
  have y := k.at_end
  rw [a] at y
  obtain ⟨u,g,rfl⟩ := cube_root k.pos.le
  obtain ⟨v,b,rfl⟩ := cube_root (k.pos.le.trans j.1)
  exact y.not_lt (p.before_size ⟨root_le l g,root_le j.1 b⟩ (root_le j.2 r.le) z)

end Branch
end Pure

end

/-! ## The two definitions of the physical wave count agree -/

section
namespace Pure
open Ray
variable {L a m q c δ H : ℝ} {n : ℕ}

variable {R S U B K β C s t x y r u d : ℝ} {f : Shot}

namespace Branch
variable (p : Branch L q c)
open Radial
variable {e : ℝ}

theorem label_value (h : Pinned p.profile x) (u j : ℝ)
    (l : L^3≤run p.profile x 1 u)
    (k : Cut p.profile x 1 (q/8) (run p.profile x 1 u))
    (r : L^3≤run p.profile x (-1) j)
    (d : Cut p.profile x (-1) (q/8) (run p.profile x (-1) j)) :
    number p.profile u j=2*p.n := by
  rw [count_at_origin h,←p.wave_count.2]
  apply congrArg Set.ncard
  obtain ⟨i,y⟩ := p.bridge h (by norm_num) l k
  obtain ⟨o,z⟩ := p.bridge h (by norm_num) r d
  ext t
  change t∈Ioo _ (p.length-run p.profile x (-1) j) ∩ {s | p.z.x.k s=0} ↔
    t∈Ioo (p.z.R^3) (p.length-p.z.R^3) ∩ {s | p.z.x.k s=0}
  constructor
  · rintro ⟨⟨a,b⟩,e⟩
    refine ⟨⟨lt_of_not_ge (fun v => y t ⟨a.le,v⟩ e),lt_of_not_ge ?_⟩,e⟩
    intro f
    exact z (p.length-t) ⟨by linarith only [b],by linarith only [f]⟩ ((p.reflect_k t).trans e)
  rintro ⟨⟨a,b⟩,e⟩
  exact ⟨⟨i.trans_lt a,b.trans_le (sub_le_sub_left o _)⟩,e⟩

end Branch
end Pure

end

/-! ## Read the two signs from the turn and the sign of the pitch -/

section
open Excess Excess.Local Excess.Winding Spiral
namespace Radial
variable {p : Profile} {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ} {y u j : ℕ → ℝ}
variable {x s t a b e R M ε C q σ τ : ℝ} {v : Vector4}
variable {N : ℕ → ℕ}

theorem Sheet.turn_signs (d : Sheet P y u j σ τ q N) :
    σ^2=1 ∧ τ^2=1 ∧ ∀ᶠ n in atTop, (P n).rotation=(σ-τ)*π := by
  obtain ⟨_,_,_,_,_,_,k⟩ := d.cut
  exact ⟨k.left.last.sign.sq,k.right.last.sign.sq,
    Excess.Winding.turn k.left.center.small k.left.last k.right.last⟩

end Radial

namespace Pure
open Radial
variable {L c : ℝ} {N : ℕ → ℕ}

theorem identify {z : ℕ → Branch L q c}
    (d : Sheet (fun i => (z i).profile) y u j σ τ (q/8) N) :
    σ=1 ∧ τ= -1 ∧ ∀ᶠ i in atTop, N i=2*(z i).n := by
  obtain ⟨a,b,k⟩ := d.turn_signs
  obtain ⟨n,h⟩ := k.exists
  rw [(z n).rotation] at h
  have e := mul_right_cancel₀ pi_pos.ne' h
  have S : σ=1 := by
    rcases sq_eq_one_iff.mp a with m|m
    · exact m
    rcases sq_eq_one_iff.mp b with l|l <;> linarith only [e,l,m]
  refine ⟨S,by linarith only [S,e],?_⟩
  obtain ⟨_,_,_,_,_,_,f⟩ := d.cut
  have v := pinned f.left.center (Eventually.of_forall (fun i => (z i).origin))
  have l := run_top f.left.center (e:=1) (by norm_num) f.left.approach (by norm_num)
  have r := run_top f.right.center (e:=-1) (by norm_num) f.right.approach (by norm_num)
  filter_upwards [d.count,v,l.eventually (eventually_ge_atTop (L^3)),
    r.eventually (eventually_ge_atTop (L^3)),f.left.cut,f.right.cut] with i m x g w y₁ y₂
  exact m.symm.trans ((z i).label_value x _ _ g y₁ w y₂)

end Pure

end

end NearMinimum

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.NearMinimum.Pure.Branch.origin
#print axioms ClosedSimilarity.Limits.NearMinimum.Pure.Branch.cut_formula
#print axioms ClosedSimilarity.Limits.NearMinimum.Pure.Branch.tip_size
#print axioms ClosedSimilarity.Limits.NearMinimum.Pure.Branch.before_zero
#print axioms ClosedSimilarity.Limits.NearMinimum.Pure.Branch.before_size
#print axioms ClosedSimilarity.Limits.NearMinimum.Pure.Branch.bridge
#print axioms ClosedSimilarity.Limits.NearMinimum.Pure.Branch.label_value
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.Sheet.turn_signs
#print axioms ClosedSimilarity.Limits.NearMinimum.Pure.identify

import SolitonClassification.Families.Readout

/-! # Deformation outside a countable set -/

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Families

/-- A one-parameter family of automorphisms of the open unit interval. -/
def glide (a t : ℝ) := (1+((1-a)/a)*Real.exp t)⁻¹

theorem glide_ratio {a : ℝ} (u : a∈Ioo (0:ℝ) 1) : 0<(1-a)/a :=
  div_pos (sub_pos.mpr u.2) u.1

theorem glide_mem {a : ℝ} (u : a∈Ioo (0:ℝ) 1) (t : ℝ) :
    glide a t∈Ioo (0:ℝ) 1 := by
  have v := mul_pos (glide_ratio u) (Real.exp_pos t)
  exact ⟨inv_pos.mpr (by linarith),inv_lt_one_of_one_lt₀ (by linarith)⟩

theorem glide_injective {a : ℝ} (u : a∈Ioo (0:ℝ) 1) : Function.Injective (glide a) := by
  intro t s e
  exact Real.exp_injective (mul_left_cancel₀ (glide_ratio u).ne'
    (add_left_cancel (inv_injective e)))

theorem glide_start {a : ℝ} (u : a∈Ioo (0:ℝ) 1) : glide a 0=a := by
  unfold glide
  have k := u.1.ne'
  rw [Real.exp_zero,mul_one,inv_eq_iff_eq_inv];field_simp;ring

theorem glide_an {a : ℝ} (u : a∈Ioo (0:ℝ) 1) : ContDiff ℝ ω (glide a) := by
  have e : ContDiff ℝ ω (fun t => 1+((1-a)/a)*Real.exp t) := by fun_prop
  refine e.inv fun t => ?_
  have j := mul_pos (glide_ratio u) (Real.exp_pos t)
  exact (add_pos zero_lt_one j).ne'

end ClosedSimilarity.Families

namespace ClosedSimilarity.Families

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} {s : Set E}

/-- The readout also certifies that the derivative cannot vanish. -/
def ArcThrough (s : Set E) (p : E) := ∃ g : ℝ → E,
    ContDiff ℝ ω g ∧ Function.Injective g ∧ g 0=p ∧ (∀ t,g t∈s) ∧
    ∃ (D : E → ℝ) (a : ℝ),ContDiff ℝ ω D ∧ a∈Ioo (0:ℝ) 1 ∧ ∀ t,D (g t)=glide a t

theorem patch_arc [CompleteSpace E] (P : Patch n E) (positive : 0<P.dim)
    (v : ∀ x∈cube P.dim,P.param x∈s) {x : Space P.dim} (k : x∈cube P.dim) :
    ArcThrough s (P.param x) := by
  let i : Fin P.dim := ⟨0,positive⟩
  let h (t : ℝ) (j : Fin P.dim) := glide (x j) t
  have y (t : ℝ) : h t∈cube P.dim := fun j => glide_mem (k j) t
  have z : ContDiff ℝ ω h := contDiff_pi.mpr (fun j => glide_an (k j))
  have e (t : ℝ) : P.decode (P.param (h t))=h t := P.recover _ (y t)
  refine ⟨P.param ∘ h,?_,?_,?_,fun t => v _ (y t),fun w => P.decode w i,x i,
    contDiff_pi.mp P.inverse i,k i,fun t => congrFun (e t) i⟩
  · exact contDiff_iff_contDiffAt.mpr fun t =>
      ((P.analytic _ (y t)).comp z.contDiffAt.analyticAt).contDiffAt
  · intro t u r
    exact glide_injective (k i) (congrFun (P.inj (y t) (y u) r) i)
  · exact congrArg P.param (funext fun j => glide_start (k j))

end ClosedSimilarity.Families

namespace ClosedSimilarity.Families

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} {s : Set E}

theorem Catalogue.exceptional [CompleteSpace E] (A : Catalogue n s) :
    {p | p∈s ∧ ¬ArcThrough s p}.Countable := by
  have := A.count
  have c := countable_range (fun i => (A.chart i).param (fun _ => 1/2))
  apply c.mono
  rintro y ⟨q,r⟩
  obtain ⟨i,x,j,rfl⟩ := (A.range y).mp q
  by_cases d : 0<(A.chart i).dim
  · exact (r (patch_arc (A.chart i) d
      (fun w h => (A.range _).mpr ⟨i,w,h,rfl⟩) j)).elim
  · refine ⟨i,congrArg (A.chart i).param ?_⟩
    funext a;exact (d (Nat.zero_le a.val |>.trans_lt a.isLt)).elim

theorem Tame.exceptional [FiniteDimensional ℝ E] (h : Tame s) :
    {p | p∈s ∧ ¬ArcThrough s p}.Countable :=
  h.atlas.catalogue.some.exceptional

theorem no_arc_iff [FiniteDimensional ℝ E] (h : Tame s) :
    s.Countable ↔ ∀ p∈s,¬ArcThrough s p := by
  constructor
  · rintro u p _ ⟨g,_,e,_,a,_⟩
    have := u.to_subtype
    have z : Function.Injective (fun t => (⟨g t,a t⟩ : s)) :=
      fun _ _ j => e (congrArg Subtype.val j)
    exact not_countable z.countable
  · exact fun k => by apply h.exceptional.mono;intro p a; exact ⟨a,k p a⟩

end ClosedSimilarity.Families

namespace ClosedSimilarity.Families

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} {s : Set E}

theorem regular_arc {p : E} (h : ArcThrough s p) :
    ∃ g : ℝ → E,ContDiff ℝ ω g ∧ Function.Injective g ∧ g 0=p ∧
      (∀ t,g t∈s) ∧ ∀ t,deriv g t≠0 := by
  obtain ⟨g,ag,j,z,m,D,a,u,v,w⟩ := h
  refine ⟨g,ag,j,z,m,?_⟩
  intro t e
  have b := (u.differentiable (by simp) (g t)).hasFDerivAt.comp_hasDerivAt t
    (ag.differentiable (by simp) t).hasDerivAt
  have d : D ∘ g=glide a := funext w
  rw [d,e,map_zero] at b
  have l := mul_pos (glide_ratio v) (Real.exp_pos t)
  have y := (((Real.hasDerivAt_exp t).const_mul ((1-a)/a)).const_add 1).inv
    (add_pos zero_lt_one l).ne'
  exact (div_ne_zero (neg_ne_zero.mpr l.ne') (pow_ne_zero 2 (add_pos zero_lt_one l).ne'))
    (y.unique b)

end ClosedSimilarity.Families

#print axioms ClosedSimilarity.Families.glide_injective
#print axioms ClosedSimilarity.Families.glide_an
#print axioms ClosedSimilarity.Families.patch_arc
#print axioms ClosedSimilarity.Families.Tame.exceptional
#print axioms ClosedSimilarity.Families.no_arc_iff
#print axioms ClosedSimilarity.Families.regular_arc

import SolitonClassification.Preparation.Companion

/-! # Choosing one common scale at a multiple root -/

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
set_option maxHeartbeats 7000000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Preparation

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

theorem linear_at_zero {H : V → V} {A : V → Op V} {r : ℝ}
    (e : AnalyticAt ℝ A 0) (h : ∀ᶠ y in 𝓝 0,H y = A y (r • y)) :
    H 0=0 ∧ HasFDerivAt H (r • A 0) 0 := by
  constructor
  · rw [h.self_of_nhds,smul_zero,map_zero]
  · have d := e.differentiableAt.hasFDerivAt.clm_apply
      ((hasFDerivAt_id (𝕜:=ℝ) (0:V)).const_smul r)
    refine HasFDerivAt.congr_of_eventuallyEq ?_ h
    apply d.congr_fderiv
    ext y;simp

theorem directed_deriv {H : V → V} {A : Op V}
    (d : HasFDerivAt H A 0) (L : V →L[ℝ] ℝ) (v : V) :
    HasDerivAt (fun t : ℝ => L (H (t • v))) (L (A v)) 0 := by
  have u := (hasDerivAt_id' (0:ℝ)).smul_const v
  simp only [one_smul] at u
  have e : HasFDerivAt H A ((0:ℝ) • v) := by rw [zero_smul];exact d
  exact L.hasFDerivAt.comp_hasDerivAt _ (e.comp_hasDerivAt _ u)

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

variable {p : FormalMultilinearSeries ℝ (E × ℝ) ℝ} {f : E × ℝ → ℝ}

def place (r : ℝ) (z : E × Space (n+1)) : E × Op (Space (n+1)) :=
  (z.1,r • companion z.2)

def run (n : ℕ) (p : FormalMultilinearSeries ℝ (E × ℝ) ℝ) (r : ℝ)
    (z : E × Space (n+1)) := value p (basis 0) (place r z)

def slope (n : ℕ) (p : FormalMultilinearSeries ℝ (E × ℝ) ℝ) (r : ℝ) :
    Op (Space (n+1)) :=
  r^(n+1) • (tail (Space (n+1)) p (n+1)).sum (r • companion 0)

theorem vertical_slope {r : ℝ}
    (k : AnalyticAt ℝ (tail (Space (n+1)) p (n+1)).sum (r • companion 0))
    (y : ∀ᶠ M : Op (Space (n+1)) in 𝓝 (r • companion 0),
      value p (basis 0) (0,M)=(tail (Space (n+1)) p (n+1)).sum M
        ((M^(n+1)) (basis 0))) :
    run n p r 0=0 ∧
      HasFDerivAt (fun u => run n p r (0,u)) (slope n p r) 0 := by
  let B := fun u : Space (n+1) => r • companion u
  have a : ContDiff ℝ ω B := (contDiff_const (c:=r)).smul (companion_smooth n)
  refine linear_at_zero (H:=fun u => run n p r (0,u)) (A:=(tail (Space (n+1)) p (n+1)).sum ∘ B)
    (r:=r^(n+1)) (k.comp (f:=B) (x:=0) a.contDiffAt.analyticAt) ?_
  filter_upwards [(a.continuous.tendsto 0).eventually y] with u j
  dsimp [B] at j
  rw [scaled_cycle] at j
  exact j

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

variable {p : FormalMultilinearSeries ℝ (E × ℝ) ℝ} {f : E × ℝ → ℝ}

structure Ready (n : ℕ) (p : FormalMultilinearSeries ℝ (E × ℝ) ℝ)
    (r : ℝ) : Prop where
  pos : 0 < r
  analytic : AnalyticAt ℝ (run n p r) 0
  origin : run n p r 0=0
  derivative : HasFDerivAt (fun u => run n p r (0,u)) (slope n p r) 0
  regular : IsUnit (slope n p r)
  nonzero : read (n+1) 0 (slope n p r (basis 0))≠0
  near : ∀ᶠ z : E × Space (n+1) in 𝓝 0,good p (basis 0) (place r z)

theorem place_smooth (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℝ) (n : ℕ) : ContDiff ℝ ω (place (E:=E) (n:=n) r) :=
  contDiff_fst.prodMk ((contDiff_const (c:=r)).smul ((companion_smooth n).comp contDiff_snd))

theorem ready_reg {r : ℝ} (a : 0 < r)
    (j : IsUnit ((tail (Space (n+1)) p (n+1)).sum (r • companion 0)))
    (l : read (n+1) 0 ((tail (Space (n+1)) p (n+1)).sum (r • companion 0) (basis 0))≠0) :
    IsUnit (slope n p r) ∧ read (n+1) 0 (slope n p r (basis 0))≠0 := by
  have e := pow_ne_zero (n+1) a.ne'
  refine ⟨smul_bijective e j,?_⟩
  rw [slope,smul_apply,map_smul,smul_eq_mul]
  exact mul_ne_zero e l

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

variable {p : FormalMultilinearSeries ℝ (E × ℝ) ℝ} {f : E × ℝ → ℝ}

theorem choose_scale (h : 0 < p.radius) (w : leading p (n+1)) :
    ∃ r, Ready n p r := by
  let e : Space (n+1) := basis 0
  let L := read (n+1) 0
  have m : L e=1 := by simp [L,e,on_basis]
  let J (r : ℝ) := r • companion (0:Space (n+1))
  have t : Tendsto J (𝓝 0) (𝓝 0) := by
    have c : Continuous J := by unfold J;fun_prop
    simpa only [J,zero_smul] using c.tendsto 0
  have f : Tendsto (fun r => ((0:E),J r)) (𝓝 0) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds t
  have g := t.eventually ((near_factor w e h).eventually_nhds.and (near_unit e L m h w))
  obtain ⟨r,a,⟨u,y,i,k⟩,b,q⟩ := small (g.and (f.eventually (open_good e h)))
  obtain ⟨z,d⟩ := vertical_slope (n:=n) (r:=r) y u
  have A := place_smooth E r n
  have B := ready_reg (n:=n) a i k
  exact ⟨r,a,b.comp (f:=place (n:=n) r) (x:=0) A.contDiffAt.analyticAt,z,d,
    B.1,B.2,(A.continuous.tendsto 0).eventually q⟩

end ClosedSimilarity.Preparation

#print axioms ClosedSimilarity.Preparation.linear_at_zero
#print axioms ClosedSimilarity.Preparation.directed_deriv
#print axioms ClosedSimilarity.Preparation.vertical_slope
#print axioms ClosedSimilarity.Preparation.ready_reg
#print axioms ClosedSimilarity.Preparation.choose_scale

import SolitonClassification.Preparation.Remainder

/-! # Real analytic Weierstrass preparation -/

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
set_option maxHeartbeats 7000000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Preparation

variable {n : ℕ}

def stretch (r : ℝ) (v : Space n) : Space n := fun i => r^n * v i/r^i.val

theorem stretch_smooth (n : ℕ) (r : ℝ) : ContDiff ℝ ω (stretch (n:=n) r) := by
  unfold stretch;fun_prop

theorem scaled_rem {r : ℝ} (a : 0<r) (v : Space n) (t : ℝ) :
    remainder (stretch r v) t=r^n * remainder v (t/r) := by
  rw [remainder,remainder,read_apply,read_apply,mul_sub,←mul_pow,mul_div_cancel₀ _ a.ne']
  rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [stretch,div_pow]
  field_simp

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

variable {p : FormalMultilinearSeries ℝ (E × ℝ) ℝ} {f : E × ℝ → ℝ}

variable {r : ℝ} {u : E → Space (n+1)}

def Prepared (f : E × ℝ → ℝ) (m : ℕ) :=
  ∃ (a : E → Space m) (g : E × ℝ → ℝ), AnalyticAt ℝ a 0 ∧ a 0=0 ∧
    AnalyticAt ℝ g 0 ∧ g 0≠0 ∧ ∀ᶠ y in 𝓝 0,f y=remainder (a y.1) y.2 * g y

theorem undo_scale (w : HasFPowerSeriesAt f p 0) (h : u 0=0)
    (b : AnalyticAt ℝ u 0) (j : Ready n p r)
    (e : ∀ᶠ x in 𝓝 0,run n p r (x,u x)=0) : Prepared f (n+1) := by
  obtain ⟨G,k,s,c⟩ := extract_unit w h b j e
  let D (y : E × ℝ) := (y.1,y.2/r)
  have i : D 0=0 := by simp [D]
  have d : ContDiff ℝ ω D := by unfold D;fun_prop
  have a : AnalyticAt ℝ G (D 0) := by rw [i];exact k
  have z := pow_ne_zero (n+1) j.pos.ne'
  refine ⟨stretch r ∘ u,fun y => G (D y)/r^(n+1),
    (stretch_smooth _ _).contDiffAt.analyticAt.comp b,?_,
    (a.comp d.contDiffAt.analyticAt).div analyticAt_const z,?_,?_⟩
  · simp [h];funext v;simp [stretch]
  · simp only [i];exact div_ne_zero s z
  · have t := d.continuous.tendsto 0
    rw [i] at t
    filter_upwards [t.eventually c] with y l
    rw [Function.comp_apply,scaled_rem j.pos,mul_comm (r^(n+1)),mul_assoc,mul_div_cancel₀ _ z]
    dsimp [D] at l
    rw [mul_div_cancel₀ _ j.pos.ne',Prod.mk.eta] at l
    exact l

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

variable {p : FormalMultilinearSeries ℝ (E × ℝ) ℝ} {f : E × ℝ → ℝ}

/-- Real analytic Weierstrass preparation. The order is the first nonzero
Taylor coefficient in the vertical direction. -/
theorem prepare_order [FiniteDimensional ℝ E] (w : HasFPowerSeriesAt f p 0)
    {m : ℕ} (b : 0<m) (d : leading p m) : Prepared f m := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero b.ne'
  obtain ⟨r,j⟩ := choose_scale w.radius_pos d
  obtain ⟨u,h,a,e⟩ := coefficients j
  exact undo_scale w h a j e

theorem preparation [FiniteDimensional ℝ E] (h : AnalyticAt ℝ f 0)
    (k : f 0=0) (b : ¬∀ᶠ t in 𝓝 (0:ℝ),f (0,t)=0) :
    ∃ m : ℕ,0<m ∧ Prepared f m := by
  obtain ⟨p,w⟩ := h
  obtain ⟨m,g,l⟩ := finite_order w k b
  exact ⟨m,g,prepare_order w g l⟩

end ClosedSimilarity.Preparation

#print axioms ClosedSimilarity.Preparation.scaled_rem
#print axioms ClosedSimilarity.Preparation.undo_scale
#print axioms ClosedSimilarity.Preparation.prepare_order
#print axioms ClosedSimilarity.Preparation.preparation

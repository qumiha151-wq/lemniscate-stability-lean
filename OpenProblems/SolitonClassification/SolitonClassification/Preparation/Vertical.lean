import SolitonClassification.Preparation.Series

/-! # Vanishing to finite order -/

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
set_option maxHeartbeats 7000000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Preparation

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

variable {p : FormalMultilinearSeries ℝ (E × ℝ) ℝ} {f : E × ℝ → ℝ}

def value (p : FormalMultilinearSeries ℝ (E × ℝ) ℝ)
    (e : V) := (matrixSeries e p).sum

def good (p : FormalMultilinearSeries ℝ (E × ℝ) ℝ)
    (e : V) (z : E × Op V) :=
    HasSum (fun n => expand e n (p n) (fun _ => z)) (value p e z)

def represents (f : E × ℝ → ℝ) (p : FormalMultilinearSeries ℝ (E × ℝ) ℝ) (z : E × ℝ) :=
    HasSum (fun n => p n (fun _ => z)) (f z)

theorem original (h : HasFPowerSeriesAt f p 0) :
    ∀ᶠ z in 𝓝 0, represents f p z := by
  simpa only [zero_add,represents] using h.eventually_hasSum

theorem value_an [CompleteSpace V] (e : V) (h : 0 < p.radius) :
    AnalyticAt ℝ (value p e) 0 :=
  ((matrixSeries e p).hasFPowerSeriesOnBall (matrix_radius e h)).analyticAt

theorem near_good [CompleteSpace V] (e : V) (h : 0 < p.radius) :
    ∀ᶠ z in 𝓝 0, good p e z := by
  have d := ((matrixSeries e p).hasFPowerSeriesOnBall (matrix_radius e h)).eventually_hasSum
  simp only [zero_add] at d
  exact d

theorem read_value {e : V} {M : Op V} {L : V →L[ℝ] ℝ} {t : ℝ} {x : E}
    (m : L e=1) (h : ∀ v,L (M v)=t * L v)
    (a : good p e (x,M)) (b : represents f p (x,t)) :
    L (value p e (x,M))=f (x,t) := by
  have j := L.hasSum a
  simp only [eigenvalue e M L t m h] at j
  exact j.unique b

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

variable {p : FormalMultilinearSeries ℝ (E × ℝ) ℝ} {f : E × ℝ → ℝ}

def leading (p : FormalMultilinearSeries ℝ (E × ℝ) ℝ) (m : ℕ) :=
  (∀ j<m,coeff p j=0) ∧ coeff p m≠0

theorem vertical_value (P : Row E n) (t : ℝ) :
    P (fun _ => (0,t))=t^n * P (fun _ => (0,1)) := by
  have j := P.map_smul_univ (fun _ => t) (fun _ => ((0:E),(1:ℝ)))
  simpa using j

theorem finite_order (h : HasFPowerSeriesAt f p 0) (k : f 0=0)
    (b : ¬∀ᶠ t in 𝓝 (0:ℝ),f (0,t)=0) : ∃ m : ℕ, 0<m ∧ leading p m := by
  classical
  have ex : ∃ n, coeff p n≠0 := by
    by_contra! d
    apply b
    have s : Tendsto (fun t : ℝ => ((0:E),t)) (𝓝 0) (𝓝 0) :=
      (continuous_const.prodMk continuous_id).tendsto _
    filter_upwards [s.eventually (original h)] with t r
    unfold represents at r
    have q (i : ℕ) : p i (fun _ => (0,t))=0 := by
      rw [vertical_value];exact mul_eq_zero_of_right _ (d i)
    simp only [q] at r
    exact r.unique hasSum_zero
  let m := Nat.find ex
  have z : leading p m := ⟨fun j hj => by_contra (Nat.find_min ex hj),Nat.find_spec ex⟩
  refine ⟨m, Nat.pos_iff_ne_zero.mpr ?_, z⟩
  intro l;rw [l] at z
  apply z.2
  have e : represents f p 0 := (original h).self_of_nhds
  have a := e.tsum_eq
  rw [←k,←a]
  change _ = ∑' i, p i (fun _ => (0: E × ℝ))
  rw [tsum_eq_single 0]
  · exact congrArg (p 0) (Subsingleton.elim _ _)
  · intro i j;change p i (fun _ => ((0:E),(0:ℝ)))=0
    rw [vertical_value,zero_pow j,zero_mul]

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

variable {p : FormalMultilinearSeries ℝ (E × ℝ) ℝ} {f : E × ℝ → ℝ}

theorem vertical_factor {m : ℕ} (k : leading p m) (e : V) (M : Op V)
    (a : good p e (0,M))
    (b : HasSum (fun j => coeff p (j+m) • M^j) ((tail V p m).sum M)) :
    value p e (0,M)=(tail V p m).sum M ((M^m) e) := by
  unfold good at a
  simp only [matrix_power] at a
  let g (i : ℕ) := coeff p i • ((M^i) e)
  have l : ∑ i ∈ Finset.range m,g i = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    unfold g;rw [k.1 _ (Finset.mem_range.mp hi),zero_smul]
  have z := (ContinuousLinearMap.apply ℝ V ((M^m) e)).hasSum b
  have u : HasSum (fun j => g (j+m)) ((tail V p m).sum M ((M^m) e)) := by
    simpa only [g,pow_add,mul_apply_eq_comp,ContinuousLinearMap.apply_apply,smul_apply] using z
  rw [hasSum_nat_add_iff m,l,add_zero] at u
  exact a.unique u

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

variable {p : FormalMultilinearSeries ℝ (E × ℝ) ℝ} {f : E × ℝ → ℝ}

theorem near_factor [CompleteSpace V] [Nontrivial V] {m : ℕ}
    (k : leading p m) (e : V) (h : 0 < p.radius) :
    ∀ᶠ M : Op V in 𝓝 0,value p e (0,M)=(tail V p m).sum M ((M^m) e) := by
  have d : Tendsto (fun M : Op V => ((0:E),M)) (𝓝 0) (𝓝 0) :=
    (continuous_const.prodMk continuous_id).tendsto _
  have b := ((tail V p m).hasFPowerSeriesOnBall (tail_radius V h m)).eventually_hasSum
  simp only [zero_add] at b
  filter_upwards [d.eventually (near_good e h),b] with M f a
  apply vertical_factor k e M f
  simpa only [tail,FormalMultilinearSeries.ofScalars_apply_eq] using a

end ClosedSimilarity.Preparation

#print axioms ClosedSimilarity.Preparation.value_an
#print axioms ClosedSimilarity.Preparation.read_value
#print axioms ClosedSimilarity.Preparation.finite_order
#print axioms ClosedSimilarity.Preparation.vertical_factor
#print axioms ClosedSimilarity.Preparation.near_factor

import SolitonClassification.PitchSet.EndpointDegree

/-! # A common power substitution for the coefficients -/

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Preparation.PitchSet

section
open ClosedSimilarity.ShapeMoments ClosedSimilarity.ShapeMoments.Shooting
open ClosedSimilarity.Families

open Polynomial
variable {n m d : ℕ} {P : ℝ → Polynomial ℝ} {p : Polynomial ℝ}
    {f g : ℝ → ℝ} {b : ℝ}
variable {u : ℝ → Space n}

theorem orders (a : AnalyticAt ℝ u 0) (v : u 0=0) :
    ∃ (k : Fin n → ℕ) (g : Fin n → ℝ → ℝ),∀ i,AnalyticAt ℝ (g i) 0 ∧
      (∀ᶠ x in 𝓝 (0:ℝ),u x i=x^(k i)*g i x) ∧
      ((∀ x,g i x=0) ∨ (g i 0≠0 ∧ 0<k i ∧ ¬∀ᶠ x in 𝓝 (0:ℝ),u x i=0)) := by
  have q (i : Fin n) : ∃ (k : ℕ) (g : ℝ → ℝ),AnalyticAt ℝ g 0 ∧
      (∀ᶠ x in 𝓝 (0:ℝ),u x i=x^k*g x) ∧
      ((∀ x,g x=0) ∨ (g 0≠0 ∧ 0<k ∧ ¬∀ᶠ x in 𝓝 (0:ℝ),u x i=0)) := by
    by_cases w : ∀ᶠ x in 𝓝 (0:ℝ),u x i=0
    · exact ⟨0,fun _ => 0,analyticAt_const,by simpa using w,Or.inl fun _ => rfl⟩
    have l : AnalyticAt ℝ (fun x => u x i) 0 :=
      ((ContinuousLinearMap.proj i : Space n →L[ℝ] ℝ).analyticAt _).comp a
    obtain ⟨k,g,s,t,m⟩ := l.exists_eventuallyEq_pow_smul_nonzero_iff.mpr w
    simp only [sub_zero,smul_eq_mul] at m
    refine ⟨k,g,s,m,Or.inr ⟨t,Nat.pos_of_ne_zero ?_,w⟩⟩
    rintro rfl
    have := m.self_of_nhds
    simp [v] at this
    exact t this.symm
  choose k g r using q
  exact ⟨k,g,r⟩

theorem slope_choice (k : Fin n → ℕ) (S : Finset (Fin n)) (h : S.Nonempty) :
    ∃ i∈S,∀ j∈S,k i*(n-j.val)≤k j*(n-i.val) := by
  let F (i : Fin n) : ℝ := k i/(↑(n-i.val:ℕ):ℝ)
  obtain ⟨i,b,v⟩ := Finset.exists_min_image S F h
  refine ⟨i,b,fun j h => ?_⟩
  have a (p : Fin n) : (0:ℝ)<↑(n-p.val:ℕ) := by exact_mod_cast Nat.sub_pos_of_lt p.isLt
  have := (div_le_div_iff₀ (a i) (a j)).mp (v j h)
  exact_mod_cast this

end

/-! ## The rescaled equation has a nonzero limiting coefficient -/

section
open ClosedSimilarity.ShapeMoments ClosedSimilarity.ShapeMoments.Shooting
open ClosedSimilarity.Families

open Polynomial
variable {n m d : ℕ} {P : ℝ → Polynomial ℝ} {p : Polynomial ℝ}
    {f g : ℝ → ℝ} {b : ℝ}
variable {u : ℝ → Space n}

theorem rescale_coeff (a : AnalyticAt ℝ u 0) (v : u 0=0) (z : Centered u)
    (l : ¬∀ᶠ x in 𝓝 (0:ℝ),u x=0) :
    ∃ (d r : ℕ) (w : ℝ → Space n),0<d ∧ 0<r ∧ AnalyticAt ℝ w 0 ∧ w 0≠0 ∧ Centered w ∧
      ∀ᶠ x in 𝓝[>] (0:ℝ),∀ i : Fin n,u (x^d) i=x^(r*(n-i.val))*w x i := by
  classical
  obtain ⟨k,g,H⟩ := orders a v
  let S := Finset.univ.filter (fun i => g i 0≠0)
  have nz (i : Fin n) (h : i∉S) (t : ℝ) : g i t=0 :=
    ((H i).2.2.resolve_right fun r => h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,r.1⟩)) t
  have j : S.Nonempty := by
    by_contra b
    apply l
    filter_upwards [eventually_all.mpr fun i => (H i).2.1] with t h
    exact funext fun i => (h i).trans (by rw [nz i (fun e => b ⟨_,e⟩),mul_zero];rfl)
  obtain ⟨i,h,m⟩ := slope_choice k S j
  let d := n-i.val
  let r := k i
  have pos : 0<d := Nat.sub_pos_of_lt i.isLt
  have t : g i 0≠0 := (Finset.mem_filter.mp h).2
  have pr : 0<r := ((H i).2.2.resolve_left fun v => t (v 0)).2.1
  let w (x : ℝ) (p : Fin n) := x^(k p*d-r*(n-p.val))*g p (x^d)
  refine ⟨d,r,w,pos,pr,?_,?_,?_,?_⟩
  · apply AnalyticAt.pi
    intro p
    have y : AnalyticAt ℝ (fun x : ℝ => x^d) 0 := analyticAt_id.pow _
    exact (analyticAt_id.pow _).mul ((H p).1.comp_of_eq y (zero_pow pos.ne'))
  · intro b
    apply t
    have y := congrFun b i
    simpa only [w,d,r,Nat.sub_self,pow_zero,one_mul,Pi.zero_apply,
      zero_pow (Nat.sub_pos_of_lt i.isLt).ne'] using y
  · intro p b x
    have y : p∉S := by
      intro h
      have s := (Finset.mem_filter.mp h).2
      exact ((H p).2.2.resolve_left (fun e => s (e 0))).2.2 (Eventually.of_forall (z p b))
    simp [w,nz p y]
  have A : ∀ᶠ x in 𝓝 (0:ℝ),∀ p,u x p=x^(k p)*g p x :=
    eventually_all.mpr fun p => (H p).2.1
  filter_upwards [(positive_power pos).eventually (A.filter_mono nhdsWithin_le_nhds)] with x b p
  rw [b p]
  by_cases s : p∈S
  · have J : r*(n-p.val) ≤ k p*d := m p s
    dsimp only [w]
    rw [←mul_assoc,←pow_add,Nat.add_sub_of_le J,←pow_mul,mul_comm d]
  simp [w,nz p s]

end

/-! ## Control of the rescaled roots -/

section
open ClosedSimilarity.ShapeMoments ClosedSimilarity.ShapeMoments.Shooting
open ClosedSimilarity.Families

open Polynomial
variable {n m d : ℕ} {P : ℝ → Polynomial ℝ} {p : Polynomial ℝ}
    {f g : ℝ → ℝ} {b : ℝ}

theorem rescale_root {v u : Space n} {x y : ℝ} {r : ℕ} (h : 0<x)
    (w : ∀ i : Fin n,u i=x^(r*(n-i.val))*v i) (q : remainder u y=0) :
    remainder v (y/x^r)=0 := by
  have e : y=(y/x^r)*x^r := (div_mul_cancel₀ _ (pow_pos h _).ne').symm
  rw [e] at q
  generalize y/x^r=z at q ⊢
  have g : ∀ i : Fin n,(z*x^r)^i.val*u i=(x^r)^n*(z^i.val*v i) := by
    intro i
    have l : (x^r)^i.val*(x^r)^(n-i.val)=(x^r)^n := by
      rw [←pow_add,Nat.add_sub_of_le i.isLt.le]
    rw [w i,mul_pow,pow_mul]
    linear_combination z^i.val*v i*l
  rw [remainder,read_apply,mul_pow,Finset.sum_congr rfl (fun i _ => g i),
    ←Finset.mul_sum,mul_comm (z^n),←mul_sub] at q
  rw [remainder,read_apply]
  exact (mul_eq_zero.mp q).resolve_left (by positivity)

theorem root_estimate (v : 0<n) (u : Space n) {y : ℝ} (e : remainder u y=0) :
    |y|≤1+∑ i,|u i| := by
  by_contra! k
  have t : (1:ℝ)< |y| := lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) k
  rw [remainder,read_apply,sub_eq_zero] at e
  have J : |y|^n≤|y|^(n-1)*(∑ i,|u i|) := by
    rw [←abs_pow,e,Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply Finset.sum_le_sum
    intro i _
    rw [abs_mul,abs_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ t.le (by omega)) (abs_nonneg _)
  have d : ∑ i,|u i|< |y| := by linarith only [k]
  apply (not_lt_of_ge J)
  exact (mul_lt_mul_of_pos_left d (pow_pos (zero_lt_one.trans t) (n-1))).trans_eq
    (by rw [←pow_succ,Nat.sub_add_cancel v])

end

end ClosedSimilarity.Preparation.PitchSet

#print axioms ClosedSimilarity.Preparation.PitchSet.rescale_coeff

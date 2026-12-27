import SolitonClassification.Moduli.Theorem

/-! # The degree at a nonzero centered fibre decreases -/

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

/-- Analyticity at the endpoint after a power reparametrization. -/
def Lifted (f : ℝ → ℝ) (b : ℝ) :=
  ∃ d : ℕ,0<d ∧ ∃ g : ℝ → ℝ,AnalyticAt ℝ g 0 ∧ g 0=b ∧
    ∀ᶠ t in 𝓝[>] (0:ℝ),g t=f (t^d)

theorem positive_power (v : 0<d) :
    Tendsto (fun t : ℝ => t^d) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.mono self_mem_nhdsWithin fun _ j => pow_pos j _⟩
  have k : Tendsto (fun t : ℝ => t^d) (𝓝[>] 0) (𝓝 ((0:ℝ)^d)) :=
    (((continuousAt_id' (0:ℝ)).pow d).continuousWithinAt (s:=Ioi (0:ℝ))).tendsto
  rwa [zero_pow v.ne'] at k

theorem factor_degree (v : p≠0) (a : ContinuousAt f 0)
    (e : ∀ᶠ t in 𝓝[>] (0:ℝ),p.eval t=t^m*f t) : X^m ∣ p := by
  induction m generalizing p with
  | zero => simp
  | succ n ih =>
    have t : Tendsto (fun x : ℝ => p.eval x) (𝓝[>] 0) (𝓝 0) := by
      have h := ((continuousAt_id' (0:ℝ)).pow (n+1)).mul a
      have c := (h.continuousWithinAt (s:=Ioi (0:ℝ))).tendsto
      simp only [Pi.mul_apply,Pi.pow_apply,zero_pow (Nat.succ_ne_zero _),zero_mul] at c
      exact c.congr' (EventuallyEq.symm e)
    have l : p.eval 0=0 := tendsto_nhds_unique
      (p.continuous.continuousWithinAt (s:=Ioi (0:ℝ))).tendsto t
    obtain ⟨q,rfl⟩ := X_dvd_iff.mpr (show p.coeff 0=0 by rwa [coeff_zero_eq_eval_zero])
    rw [pow_succ']
    refine mul_dvd_mul_left _ (ih (by rintro rfl;simp at v) ?_)
    filter_upwards [e,self_mem_nhdsWithin] with x h i
    rw [eval_mul,eval_X,pow_succ',mul_assoc] at h
    exact mul_left_cancel₀ (ne_of_gt i) h

end

/-! ## Local monic equation along a continuous root -/

section
open ClosedSimilarity.ShapeMoments ClosedSimilarity.ShapeMoments.Shooting
open ClosedSimilarity.Families

open Polynomial
variable {n m d : ℕ} {P : ℝ → Polynomial ℝ} {p : Polynomial ℝ}
    {f g : ℝ → ℝ} {b : ℝ}

theorem local_factor (c : Family 0 P) (z : P 0≠0) (h : Tendsto f (𝓝[>] 0) (𝓝 b))
    (e : ∀ᶠ x in 𝓝[>] (0:ℝ),(P x).eval (f x)=0) :
    ∃ n : ℕ,0<n ∧ X^n ∣ taylor b (P 0) ∧ ∃ u : ℝ → Space n,
      AnalyticAt ℝ u 0 ∧ u 0=0 ∧ ∀ᶠ x in 𝓝[>] (0:ℝ),remainder (u x) (f x-b)=0 := by
  have v : taylor b (P 0)≠0 := by
    intro w
    have j := congrArg (taylor (-b)) w
    simp [taylor_taylor,z] at j
  let F (p : ℝ × ℝ) := (P p.1).eval (p.2+b)
  have a : AnalyticAt ℝ F 0 :=
    (c.joint.self_of_nhds b).comp_of_eq (analyticAt_fst.prod
      (analyticAt_snd.add analyticAt_const)) (by simp)
  let r (x : ℝ) := (x,f x-b)
  have j : Tendsto r (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id |>.prodMk_nhds
      (show Tendsto (fun x => f x-b) (𝓝[>] 0) (𝓝 0) by simpa using h.sub_const b)
  have l : ∀ᶠ x in 𝓝[>] (0:ℝ),F (r x)=0 := by simpa [F,r] using e
  have k : F 0=0 := tendsto_nhds_unique (a.continuousAt.tendsto.comp j)
    (tendsto_const_nhds.congr' (EventuallyEq.symm l))
  have q : ¬∀ᶠ t in 𝓝 (0:ℝ),F (0,t)=0 := by
    intro w
    obtain ⟨s,t,p,o⟩ := mem_nhds_iff_exists_Ioo_subset.mp w
    apply Ioo_infinite (p.1.trans p.2)
    exact (finite_setOfPred_isRoot v).subset fun r i => by
      rw [mem_ofPred_eq,IsRoot,taylor_eval];exact o i
  obtain ⟨n,d,u,g,A,U,G,W,H⟩ := preparation a k q
  refine ⟨n,d,?_,u,A,U,?_⟩
  · have t : ContinuousAt (fun x : ℝ => g (0,x)) 0 :=
      G.continuousAt.tendsto.comp (show Tendsto (fun x : ℝ => ((0:ℝ),x)) (𝓝 0) (𝓝 0)
        from tendsto_const_nhds.prodMk_nhds tendsto_id)
    apply factor_degree v t
    filter_upwards [(show Tendsto (fun x : ℝ => ((0:ℝ),x)) (𝓝[>] 0) (𝓝 0) from
      tendsto_const_nhds.prodMk_nhds nhdsWithin_le_nhds).eventually H] with x i
    simpa only [F,taylor_eval,U,remainder,map_zero,sub_zero] using i
  filter_upwards [l,j.eventually H,j.eventually (G.continuousAt.eventually_ne W)] with x y h k
  exact (mul_eq_zero.mp (h.symm.trans y)).resolve_right k

end

/-! ## Readout of monic coefficients -/

section
open ClosedSimilarity.ShapeMoments ClosedSimilarity.ShapeMoments.Shooting
open ClosedSimilarity.Families

open Polynomial
variable {n m d : ℕ} {P : ℝ → Polynomial ℝ} {p : Polynomial ℝ}
    {f g : ℝ → ℝ} {b : ℝ}
variable {u : ℝ → Space n}

theorem top_coeff (u : ℝ → Space n) (t : ℝ) {j : ℕ} (d : n≤j) :
    (weier u t).coeff j=if j=n then 1 else 0 := by
  rw [weier,coeff_sub,coeff_X_pow,finsetSum_coeff]
  rw [Finset.sum_eq_zero (fun i _ => ?_),sub_zero]
  rw [coeff_C_mul_X_pow,if_neg ((i.isLt.trans_le d).ne')]
 
theorem lower_coeff (u : ℝ → Space n) (t : ℝ) (i : Fin n) :
    (weier u t).coeff i.val= -u t i := by
  rw [weier,coeff_sub,coeff_X_pow,if_neg i.isLt.ne,finsetSum_coeff,zero_sub]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h
    rw [coeff_C_mul_X_pow,if_neg (fun k => h (Fin.ext k.symm))]
  simp

theorem weier_degree (u : ℝ → Space n) (t : ℝ) :
    (weier u t).natDegree=n := by
  apply le_antisymm
  · exact natDegree_le_iff_coeff_eq_zero.mpr fun j h =>
      (top_coeff u t h.le).trans (if_neg h.ne')
  exact le_natDegree_of_ne_zero (by rw [top_coeff u t le_rfl];simp)

theorem weier_monic (u : ℝ → Space n) (t : ℝ) : (weier u t).Monic := by
  rw [Monic,leadingCoeff,weier_degree,top_coeff u t le_rfl];simp

theorem weier_zero (e : u 0=0) : weier u 0=X^n := by simp [weier,e]

def low (n : ℕ) (P : ℝ → Polynomial ℝ) (t : ℝ) : Space n :=
  fun i => -(P t).coeff i.val

theorem from_low (P : ℝ → Polynomial ℝ) (t : ℝ) (h : (P t).Monic) (j : (P t).natDegree=n) :
    weier (low n P) t=P t := by
  ext i
  rcases lt_trichotomy i n with w | w | w
  · have l := lower_coeff (low n P) t (⟨i,w⟩ : Fin n)
    simpa [low] using l
  · subst i
    rw [top_coeff _ _ le_rfl,if_pos rfl,←j,h.coeff_natDegree]
  exact (top_coeff _ _ w.le).trans
    ((if_neg w.ne').trans (coeff_eq_zero_of_natDegree_lt (by omega)).symm)

end

/-! ## Removing the next-to-leading coefficient -/

section
open ClosedSimilarity.ShapeMoments ClosedSimilarity.ShapeMoments.Shooting
open ClosedSimilarity.Families

open Polynomial
variable {n m d : ℕ} {P : ℝ → Polynomial ℝ} {p : Polynomial ℝ}
    {f g : ℝ → ℝ} {b : ℝ}
variable {u : ℝ → Space n}

theorem translated (a : Family 0 P) (c : AnalyticAt ℝ f 0) (k : ℕ) :
    AnalyticAt ℝ (fun x => (taylor (f x) (P x)).coeff k) 0 := by
  have l : Family 0 (fun x => hasseDeriv k (P x)) := by
    constructor
    · intro j
      simp only [hasseDeriv_coeff];exact analyticAt_const.mul (a.analytic _)
    obtain ⟨m,e⟩ := a.bounded
    exact ⟨m,fun x => (natDegree_hasseDeriv_le _ _).trans (le_trans (Nat.sub_le _ _) (e x))⟩
  simp only [taylor_coeff]
  exact (l.joint.self_of_nhds (f 0)).comp (f:=fun x => (x,f x)) (analyticAt_id.prod c)

theorem leading_shift {r : ℝ} (h : p.Monic) (j : p.natDegree=n+1) :
    (taylor r p).coeff n = p.coeff n + (n+1:ℕ)*r := by
  have w : hasseDeriv n p=C (p.coeff n)+C (↑(n+1:ℕ):ℝ)*X := by
    ext i
    rw [hasseDeriv_coeff,coeff_add,←pow_one (X : Polynomial ℝ),coeff_C_mul_X_pow,coeff_C]
    match i with
    | 0 => simp
    | 1 =>
      have a : p.coeff (n+1)=1 := j ▸ h.coeff_natDegree
      simp [add_comm 1 n,a,Nat.choose_succ_self_right]
    | i+2 => rw [coeff_eq_zero_of_natDegree_lt (by omega)];simp
  rw [taylor_coeff,w]
  simp

def Centered (u : ℝ → Space n) := ∀ i : Fin n,i.val+1=n → ∀ t,u t i=0

theorem center (a : AnalyticAt ℝ u 0) (v : u 0=0) :
    ∃ (c : ℝ → ℝ) (w : ℝ → Space n),AnalyticAt ℝ c 0 ∧ c 0=0 ∧
      AnalyticAt ℝ w 0 ∧ w 0=0 ∧ Centered w ∧
      ∀ t z,remainder (w t) z=remainder (u t) (z+c t) := by
  let c (t : ℝ) := -((weier u t).coeff (n-1))/(n:ℝ)
  have h : AnalyticAt ℝ c 0 := ((weier_family a).analytic (n-1)).neg.div_const
  have b : c 0=0 := by
    unfold c
    rw [weier_zero v,coeff_X_pow]
    cases n <;> simp
  let Q (t : ℝ) := taylor (c t) (weier u t)
  refine ⟨c,low n Q,h,b,AnalyticAt.pi (fun i : Fin n =>
    (translated (weier_family a) h i.val).neg),?_,?_,?_⟩
  · funext i
    simp only [low,Q,b,taylor_zero,weier_zero v,coeff_X_pow,if_neg i.isLt.ne,neg_zero,Pi.zero_apply]
  · intro i e t
    have k : (weier u t).natDegree=i.val+1 := (weier_degree u t).trans e.symm
    simp only [low,Q,leading_shift (weier_monic u t) k,c,←e,Nat.add_sub_cancel]
    have : (↑(i.val+1:ℕ) : ℝ)≠0 := by positivity
    rw [mul_div_cancel₀ _ this];simp
  intro t z
  have k : (Q t).Monic := (leadingCoeff_taylor _ _).trans (weier_monic u t)
  have j : (Q t).natDegree=n := (natDegree_taylor _ _).trans (weier_degree _ _)
  rw [←weier_eval,from_low Q t k j,←weier_eval]
  exact taylor_eval _ _ _

end

/-! ## A nonzero centered fibre forces a strict degree drop -/

section
open ClosedSimilarity.ShapeMoments ClosedSimilarity.ShapeMoments.Shooting
open ClosedSimilarity.Families

open Polynomial
variable {n m d : ℕ} {P : ℝ → Polynomial ℝ} {p : Polynomial ℝ}
    {f g : ℝ → ℝ} {b : ℝ}
variable {u : ℝ → Space n}

theorem strict_drop (v : 0<n) (a : Centered u) (k : u 0≠0)
    (h : X^m ∣ taylor b (weier u 0)) : m<n := by
  by_contra! j
  have q : (taylor b (weier u 0)).Monic :=
    (leadingCoeff_taylor _ _).trans (weier_monic u 0)
  have z := eq_of_monic_of_dvd_of_natDegree_le (monic_X_pow m) q h
    (by rwa [natDegree_taylor,weier_degree,natDegree_X_pow])
  have e : n=m := by
    have := congrArg natDegree z
    rwa [natDegree_taylor,weier_degree,natDegree_X_pow] at this
  subst m
  have y : b=0 := by
    let i : Fin n := ⟨n-1,by omega⟩
    have d : i.val+1=n := by dsimp [i];omega
    have t := leading_shift (r:=b) (weier_monic u 0) ((weier_degree u 0).trans d.symm)
    rw [z,coeff_X_pow,if_neg i.isLt.ne,lower_coeff,a i d,d,neg_zero,zero_add] at t
    exact (mul_eq_zero.mp t.symm).resolve_left (by positivity)
  rw [y,taylor_zero] at z
  apply k
  funext i
  have w := lower_coeff u 0 i
  rw [z,coeff_X_pow,if_neg i.isLt.ne] at w
  exact neg_eq_zero.mp w.symm

end

end ClosedSimilarity.Preparation.PitchSet

#print axioms ClosedSimilarity.Preparation.PitchSet.strict_drop

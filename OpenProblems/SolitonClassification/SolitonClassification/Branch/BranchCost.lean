import SolitonClassification.Branch.ClosingBlocks

/-! # Energy bound and finiteness at every closing period -/

noncomputable section
open Filter Set Metric Real MeasureTheory
open scoped Topology NNReal ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

namespace SolitonClassification.Rotating.Branch

section
open CandidateRootBudget CandidatePitchBranch

variable {a : State} {r L s x y t T d : ℝ} {p : Parameters} {u : ℚ} {c : ℝ → Parameters}

def bend (a : State) (s : ℝ) := (rotatingK a s)^2/2
def energy (a : State) (L : ℝ) := ∫ s in 0..L,bend a s
def forceAt (a : State) (s : ℝ) := -rotatingP a s-a 4*rotatingQ a s
def flux (a : State) (s : ℝ) :=
  bend a s*rotatingQ a s+rotatingV a s*rotatingP a s-
    a 4*(bend a s*rotatingP a s-rotatingV a s*rotatingQ a s+rotatingK a s)+
    √2*(a 4*rotatingP a s-rotatingQ a s)

def cost (a : State) (s : ℝ) :=
  bend a s-forceAt a s^2+√2*(rotatingK a s*forceAt a s-1)

theorem flux_rule (g : ∀s,rotatingTrajectory a s∈outerTube) (s : ℝ) :
    HasDerivAt (flux a) (cost a s) s := by
  have k := rotatingK_derivative g s
  have v := rotatingV_derivative g s
  have p := rotatingP_derivative g s
  have q := rotatingQ_derivative g s
  have b := (k.pow 2).div_const (2:ℝ)
  convert! ((((b.mul q).add (v.mul p)).sub
    ((((b.mul p).sub (v.mul q)).add k).const_mul (a 4))).add
    (((p.const_mul (a 4)).sub q).const_mul (√2))) using 1
  simp only [cost,bend,forceAt,Nat.cast_ofNat,Nat.reduceSub,Pi.pow_apply]
  ring

theorem cost_upper (a : State) (s) : cost a s≤2*bend a s-√2 := by
  have d := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  unfold cost bend
  linarith only [sq_nonneg (forceAt a s-rotatingK a s*√2/2),
    congrArg (fun x => (rotatingK a s)^2*x) d]

theorem energy_lower (g : ∀s,rotatingTrajectory a s∈outerTube) (j : 0<L)
    (v : Returns a L) : L≤√2*energy a L := by
  have z : flux a L=flux a 0 := by
    have h : Function.Periodic (flux a) L := by
      intro s
      unfold flux bend
      rw [v.k s,v.v s,v.p s,v.q s]
    simpa using h 0
  obtain ⟨k,_,p,q,_⟩ := rotating_position_smooth g
  have b : Continuous (bend a) := (k.continuous.pow 2).div_const _
  have f : Continuous (forceAt a) := p.continuous.neg.sub (q.continuous.const_mul _)
  have c : Continuous (cost a) := (b.sub (f.pow 2)).add
    (((k.continuous.mul f).sub continuous_const).const_mul _)
  have i := b.intervalIntegrable (0:ℝ) L (μ:=volume)
  have u := c.intervalIntegrable (0:ℝ) L (μ:=volume)
  have e := intervalIntegral.integral_mono_on j.le u
    ((i.const_mul 2).sub (intervalIntegrable_const (c:=√2))) (fun s _ => cost_upper a s)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => flux_rule g s) u,
    z,sub_self,intervalIntegral.integral_sub (i.const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const,
    smul_eq_mul,sub_zero] at e
  apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2))
  rw [←mul_assoc,←sq,Real.sq_sqrt (by norm_num : (0:ℝ)≤2),mul_comm (√2) L]
  exact sub_nonneg.mp e

end

/-! ## A finite set of shifts for every bounded denominator -/

section
open CandidateRootBudget CandidatePitchBranch

variable {a : State} {r L s x y t T d : ℝ} {p : Parameters} {u : ℚ} {c : ℝ → Parameters}

def smallDen (B : ℝ) : Set ℝ :=
  {t | t∈shifts ∧ ∃ u : ℚ,rational t u ∧ (u.den:ℝ)^2≤B}

theorem small_finite (B : ℝ) : (smallDen B).Finite := by
  obtain ⟨n,z⟩ := exists_nat_gt B
  let R : Set (ℤ × ℕ) := Icc (-2*(n:ℤ)) (2*(n:ℤ)) ×ˢ Icc 0 n
  let F : ℤ × ℕ → ℝ := fun w => 2*π*((w.1:ℝ)/w.2)+112*π/57
  have f : R.Finite := (finite_Icc _ _).prod (finite_Icc _ _)
  apply (f.image F).subset
  rintro t ⟨i,u,h,j⟩
  have g : (1:ℝ)≤u.den := by exact_mod_cast u.den_pos
  have d : u.den≤n := by
    have l : (u.den:ℝ)≤n := by nlinarith only [j,z,g]
    exact_mod_cast l
  have y : |(u:ℝ)|≤2 := by
    have r : |t|≤1 := (abs_le.mpr i).trans (by norm_num [span])
    unfold rational angle at h
    have v := (abs_le.mp r)
    have k : 0<2*π := by positivity
    apply le_of_mul_le_mul_left _ k
    rw [←abs_of_pos k,←abs_mul,←h,abs_le,abs_of_pos k]
    constructor <;> linarith only [v.1,v.2,Real.two_le_pi]
  have m : |(u.num:ℝ)|≤2*(n:ℝ) := by
    have b := congrArg (fun x : ℚ => (x:ℝ)) (Rat.mul_den_eq_num u)
    push_cast at b
    rw [←b,abs_mul,abs_of_nonneg (Nat.cast_nonneg u.den : (0:ℝ)≤u.den)]
    exact mul_le_mul y (by exact_mod_cast d) (by positivity) (by norm_num)
  have k : |u.num|≤2*(n:ℤ) := by exact_mod_cast m
  refine ⟨(u.num,u.den),⟨?_,Nat.zero_le _,d⟩,?_⟩
  · simpa only [neg_mul,mem_Icc] using abs_le.mp k
  change 2*π*((u.num:ℝ)/u.den)+112*π/57=t
  rw [←Rat.cast_def]
  unfold rational angle at h
  linarith only [h]

end

/-! ## Intrinsic cost, local finiteness and escape of distinct closed pitches -/

section
open CandidateRootBudget CandidatePitchBranch

variable {a : State} {r L s x y t T d : ℝ} {p : Parameters} {u : ℚ} {c : ℝ → Parameters}

def under (c : ℝ → Parameters) (B : ℝ) :=
  {t | t∈shifts ∧ ∃ L,0<L ∧ closesAt (state (c t)) L ∧ energy (state (c t)) L*L≤B}

theorem Member.intrinsic (h : Member t p) (j : 0<L) (q : closesAt (state p) L) :
    ∃ u : ℚ,rational t u ∧ (u.den:ℝ)/40<L ∧
      (u.den:ℝ)^2/(1600*√2)<energy (state p) L*L := by
  obtain ⟨u,r,b⟩ := h.necessary j q
  refine ⟨u,r,b,?_⟩
  have v := energy_lower h.global j (returns h.global q)
  have k := pow_lt_pow_left₀ b (by positivity) (by decide : (2:ℕ)≠0)
  apply (div_lt_iff₀ (by positivity : 0<1600*√2)).mpr
  linarith only [k,mul_le_mul_of_nonneg_right v j.le]

theorem Chart.bounded (h : Chart c) (B : ℝ) : (under c B).Finite := by
  apply (small_finite (1600*√2*B)).subset
  rintro t ⟨i,L,j,q,k⟩
  obtain ⟨u,d,_,e⟩ := (h.member t i).intrinsic j q
  refine ⟨i,u,d,?_⟩
  rw [mul_comm _ B]
  exact (div_le_iff₀ (by positivity : 0<1600*√2)).mp (e.le.trans k)

theorem Chart.finitely_many (h : Chart c) (B : ℝ) :
    ((fun t => c t 4) '' under c B).Finite := (h.bounded B).image _

theorem Chart.escapes (h : Chart c) (y w : ℕ → ℝ) (r : ℕ → ℚ)
    (z : Function.Injective y) (i : ∀ n,y n∈shifts)
    (f : ∀ n,rational (y n) (r n))
    (v : ∀ n,0<w n ∧ closesAt (state (c (y n))) (w n)) :
    Tendsto (fun n => (r n).den) atTop atTop ∧
    Tendsto (fun n => energy (state (c (y n))) (w n)*w n) atTop atTop := by
  have a : Tendsto y atTop cofinite := Nat.cofinite_eq_atTop ▸ z.tendsto_cofinite
  constructor
  · apply Filter.tendsto_atTop.mpr
    intro b
    have t : ∀ᶠ x in cofinite,x∉smallDen ((b:ℝ)^2) :=
      eventually_cofinite.mpr (by simpa using small_finite ((b:ℝ)^2))
    filter_upwards [a.eventually t] with n k
    by_contra! e
    exact k ⟨i n,r n,f n,pow_le_pow_left₀ (by positivity) (by exact_mod_cast e.le) 2⟩
  apply Filter.tendsto_atTop.mpr
  intro b
  have t : ∀ᶠ x in cofinite,x∉under c b :=
    eventually_cofinite.mpr (by simpa using h.bounded b)
  filter_upwards [a.eventually t] with n k
  exact le_of_not_gt fun l => k ⟨i n,w n,(v n).1,(v n).2,l.le⟩

end

end SolitonClassification.Rotating.Branch

#print axioms SolitonClassification.Rotating.Branch.flux_rule
#print axioms SolitonClassification.Rotating.Branch.energy_lower
#print axioms SolitonClassification.Rotating.Branch.small_finite
#print axioms SolitonClassification.Rotating.Branch.Member.intrinsic
#print axioms SolitonClassification.Rotating.Branch.Chart.finitely_many
#print axioms SolitonClassification.Rotating.Branch.Chart.escapes

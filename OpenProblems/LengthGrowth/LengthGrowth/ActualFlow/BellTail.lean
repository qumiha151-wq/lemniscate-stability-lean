import LengthGrowth.ActualFlow.ScaleEndRows
import LengthGrowth.ActualFlow.ScaleSpatial

/-! The cutoff transition is stationary in the reference coordinate.
Its physical derivatives have the same exponential envelope for values
and for Lipschitz differences of the endpoint shift. -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 800000

variable {a : Profile} {L b c x : ℝ}

def tailRow (a : Profile) (L b : ℝ) (i : ℕ) (x : ℝ) :=
  iteratedDeriv i (truncated a (L+b) - a.k) (stretch L b*x)

theorem tailRow_zero (a : Profile) (hL : 2 ≤ L) (hb : |b| ≤ 1/2)
    (hx : x ≤ L/8) (i : ℕ) : tailRow a L b i x = 0 := by
  have hl : 1 ≤ L := by linarith
  apply truncated_jet_zero a (by linarith [(abs_le.mp hb).1] : 1 ≤ L+b)
  rw [← stretch_mul hl b, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hx (stretch_pos hl hb).le

theorem tailRow_formula (a : Profile) (hL : 1 ≤ L) (hb : |b| ≤ 1/2)
    {i : ℕ} (hi : i ≤ 4) (x : ℝ) :
    tailRow a L b i x = ∑ j ∈ Finset.range (i+1), (i.choose j : ℝ) *
      iteratedDeriv j (fun y => core L y - 1) x *
      ((stretch L b)⁻¹ ^ j * iteratedDeriv (i-j) (fun y => a.k y - 1) (stretch L b*x)) := by
  let f := fun y => core L y - 1
  let g := fun y => a.k y - 1
  have hm := stretch_pos hL hb
  have hf : ContDiff ℝ 4 f := (contDiff_infty.mp (core_smooth L) 4).sub contDiff_const
  have hg : ContDiff ℝ i g := (contDiff_infty.mp a.smooth.1 i).sub contDiff_const
  have hh : ContDiff ℝ i (physical (stretch L b) f) :=
    (physical_smooth _ hf).of_le (by exact_mod_cast hi)
  have eq : truncated a (L+b) - a.k = physical (stretch L b) f * g := by
    funext y
    have e := core_stretch hL hb (y / stretch L b)
    rw [mul_div_cancel₀ _ hm.ne'] at e
    rw [Pi.sub_apply,truncated,Pi.mul_apply,physical]
    unfold f g
    rw [← e]
    ring
  rw [tailRow,eq,iteratedDeriv_mul hh.contDiffAt hg.contDiffAt]
  apply Finset.sum_congr rfl
  intro j hj
  rw [physical_deriv hm hf j ((Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans hi)]
  unfold f g
  ring

theorem front_jet_five (h : Matching.Front a) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, n ≤ 5 → ∀ y : ℝ, 0 ≤ y →
      |iteratedDeriv n (fun s => a.k s - 1) y| ≤ C * Real.exp (-(1/8)*y) := by
  obtain ⟨K,hK⟩ := h.exponential_jet 5
  refine ⟨max 1 K,lt_of_lt_of_le zero_lt_one (le_max_left _ _),fun n hn y hy => ?_⟩
  have h₀ := (hK y hy).trans
    (mul_le_mul_of_nonneg_right (le_max_right 1 K) (Real.exp_pos _).le)
  rcases n with _|m
  · rw [iteratedDeriv_zero]
    exact le_trans (le_add_of_nonneg_right (abs_nonneg _))
      (le_trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)) h₀)
  rw [iteratedDeriv_succ',deriv_sub_const_fun,← iteratedDeriv_succ']
  have hm : m ∈ Finset.range 5 := Finset.mem_range.mpr hn
  refine le_trans ?_ h₀
  refine le_trans ?_ (le_add_of_nonneg_left (add_nonneg (abs_nonneg _) (abs_nonneg _)))
  exact Finset.single_le_sum (f := fun j => |iteratedDeriv (j+1) a.k y|)
    (fun _ _ => abs_nonneg _) hm

private theorem tail_shift (hL : 1 ≤ L) (hb : |b| ≤ 1/2) (hx : L/8 ≤ x) :
    stretch L b*x ∈ Ici ((L-1/2)/8) := by
  have he := mul_le_mul_of_nonneg_left hx (stretch_pos hL hb).le
  rw [← mul_div_assoc, stretch_mul hL b] at he
  rw [mem_Ici]
  linarith [(abs_le.mp hb).1]

private theorem tail_lip (h : Matching.Front a) :
    ∃ C : ℝ, 0 < C ∧ ∀ {L b c x : ℝ}, 2 ≤ L → |b| ≤ 1/2 → |c| ≤ 1/2 →
      x ∈ Icc 0 L → L/8 ≤ x → ∀ n j : ℕ, n ≤ 4 → j ≤ 4 →
      |(stretch L b)⁻¹ ^ j * iteratedDeriv n (fun y => a.k y - 1) (stretch L b*x) -
        (stretch L c)⁻¹ ^ j * iteratedDeriv n (fun y => a.k y - 1) (stretch L c*x)| ≤
        C * Real.exp (-(1/64)*L) * |b-c| := by
  obtain ⟨A,hA,hk⟩ := front_jet_five h
  refine ⟨144*(A * Real.exp (1/128)),by positivity,?_⟩
  intro L b c x hL hb hc hx ht n j hn hj
  have hl : 1 ≤ L := by linarith
  let f := fun y => a.k y - 1
  let B := A * Real.exp (1/128) * Real.exp (-(1/64)*L)
  have hB : 0 < B := by unfold B; positivity
  have hd (i : ℕ) (hi : i ≤ 5) (s : ℝ) (hs : s ∈ Ici ((L-1/2)/8)) :
      |iteratedDeriv i f s| ≤ B := by
    rw [mem_Ici] at hs
    refine (hk i hi s (by linarith)).trans ?_
    unfold B
    rw [mul_assoc,← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hA.le
  have hf : ContDiff ℝ ∞ f := a.smooth.1.sub contDiff_const
  have h₀ := hd n (by omega) _ (tail_shift hl hc ht)
  have h₁ : |iteratedDeriv n f (stretch L b*x) - iteratedDeriv n f (stretch L c*x)| ≤
      B * |b-c| := by
    have hi := (contDiff_infty.mp hf (n+1)).differentiable_iteratedDeriv n
      (by exact_mod_cast Nat.lt_succ_self n)
    have hu := (convex_Ici ((L-1/2)/8)).norm_image_sub_le_of_norm_deriv_le
      (fun y _ => hi y)
      (fun y hy => by rw [Real.norm_eq_abs, ← iteratedDeriv_succ]; exact hd _ (by omega) y hy)
      (tail_shift hl hc ht) (tail_shift hl hb ht)
    rw [Real.norm_eq_abs,Real.norm_eq_abs] at hu
    exact hu.trans (mul_le_mul_of_nonneg_left (stretch_shift_diff hl hx b c) hB.le)
  have hp : |(stretch L b)⁻¹ ^ j| ≤ 16 := by
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) (stretch_inv_bound hl hb) _).trans
      ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hj).trans (by norm_num))
  have hq : |(stretch L b)⁻¹ ^ j - (stretch L c)⁻¹ ^ j| ≤ 128 * |b-c| :=
    (stretch_pow_lip hl hb hc j hj).trans
      (mul_le_mul_of_nonneg_left (div_le_self (abs_nonneg _) hl) (by norm_num))
  have eq (p q u v : ℝ) : p*u-q*v = p*(u-v)+(p-q)*v := by ring
  rw [eq]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact (add_le_add (mul_le_mul hp h₁ (abs_nonneg _) (by norm_num))
    (mul_le_mul hq h₀ (abs_nonneg _) (by positivity))).trans_eq (by unfold B; ring)

theorem bell_tail (h : Matching.Front a) :
    ∃ C : ℝ, 0 < C ∧ ∀ {L b c : ℝ}, 2 ≤ L → |b| ≤ 1/2 → |c| ≤ 1/2 →
      ∀ i : ℕ, i ≤ 4 → ∀ x ∈ Icc 0 L,
      |tailRow a L b i x| ≤ C * Real.exp (-(1/64)*L) ∧
      |tailRow a L b i x - tailRow a L c i x| ≤ C * Real.exp (-(1/64)*L) * |b-c| := by
  obtain ⟨A,hA,ha⟩ := tail_lip h
  obtain ⟨B,hB,hk⟩ := truncated_jet_decay h
  let M := 4^4 * (1 + bound)
  have hm := bound_nonneg
  have hM : 0 < M := by unfold M; positivity
  refine ⟨max (B * Real.exp (1/128)) (2^4 * (M*A)),by positivity,?_⟩
  intro L b c hL hb hc i hi x hx
  have hl : 1 ≤ L := by linarith
  constructor
  · have hd := hk (L+b) (by linarith [(abs_le.mp hb).1]) i hi (stretch L b*x)
      (mul_nonneg (stretch_pos hl hb).le hx.1)
    refine hd.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.exp_pos _).le))
    rw [mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by linarith [(abs_le.mp hb).1])) hB.le
  by_cases ht : x ≤ L/8
  · rw [tailRow_zero a hL hb ht i,tailRow_zero a hL hc ht i,sub_self,abs_zero]
    positivity
  rw [tailRow_formula a hl hb hi,tailRow_formula a hl hc hi,← Finset.sum_sub_distrib]
  have hs : (∑ j ∈ Finset.range (i+1), (i.choose j : ℝ)) = 2^i := by
    simpa only [one_pow,one_mul,one_add_one_eq_two] using (add_pow (1:ℝ) 1 i).symm
  let E := Real.exp (-(1/64)*L)
  have hE : 0 < E := Real.exp_pos _
  calc
    _ ≤ ∑ j ∈ Finset.range (i+1), (i.choose j : ℝ) * (M*(A*E*|b-c|)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
      have hj' := (Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans hi
      rw [← mul_sub,abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (core_jet_bound hl hj' x)
        (ha hL hb hc hx (le_of_not_ge ht) _ _ ((Nat.sub_le _ _).trans hi) hj')
        (abs_nonneg _) hM.le) (Nat.cast_nonneg _)
    _ = 2^i * (M*A) * E * |b-c| := by rw [← Finset.sum_mul,hs]; ring
    _ ≤ _ := by
      have hp := (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hi) (mul_nonneg hM.le hA.le)).trans
        (le_max_right (B * Real.exp (1/128)) _)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp hE.le) (abs_nonneg _)

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.tailRow_zero
#print axioms LengthGrowth.RotatingFront.Rows.Join.tailRow_formula
#print axioms LengthGrowth.RotatingFront.Rows.Join.front_jet_five
#print axioms LengthGrowth.RotatingFront.Rows.Join.bell_tail

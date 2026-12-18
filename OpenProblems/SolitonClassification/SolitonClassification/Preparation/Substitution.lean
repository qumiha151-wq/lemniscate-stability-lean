import SolitonClassification.Preparation.Logic

/-! # Reading a function on a monic zero set -/

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
set_option maxHeartbeats 7000000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Preparation

open Polynomial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P Q R : E → Polynomial ℝ} {x o : E} {t : ℝ} {m n : ℕ}

variable {f : E × ℝ → ℝ} {u : E → Space (n+1)} {r : ℝ}

def probeAt (u : E → Space (n+1)) (r : ℝ) (x : E) :=
  (x,r • companion (stretch r⁻¹ (u x)))

theorem probeAt_an (h : AnalyticAt ℝ u 0) (r : ℝ) :
    AnalyticAt ℝ (probeAt u r) 0 :=
  (place_smooth E r n).contDiffAt.analyticAt.comp
    (analyticAt_id.prod ((stretch_smooth _ _).contDiffAt.analyticAt.comp h))

omit [NormedSpace ℝ E] in
theorem probeAt_small (h : u 0=0) :
    Tendsto (fun r => probeAt u r 0) (𝓝 0) (𝓝 0) := by
  have a : ∀ r : ℝ,stretch r⁻¹ (u 0)=0 := by intro r;funext i;simp [stretch,h]
  have t : Continuous (fun r : ℝ => ((0:E),r • companion (0:Space (n+1)))) := by fun_prop
  have b := t.tendsto 0
  simp only [zero_smul] at b
  simp only [probeAt,a];exact b

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem eigen_at (j : 0<r) (d : (weier u x).eval t=0) (v : Space (n+1)) :
    read _ (t/r) ((probeAt u r x).2 v)=t*read _ (t/r) v := by
  rw [weier_eval] at d
  have k : remainder (stretch r⁻¹ (u x)) (t/r)=0 := by
    rw [scaled_rem (inv_pos.mpr j),div_inv_eq_mul,div_mul_cancel₀ _ j.ne',d,mul_zero]
  rw [probeAt,smul_apply,map_smul,read_companion _ _ _ k,smul_eq_mul,←mul_assoc,
    mul_div_cancel₀ _ j.ne']

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

open Polynomial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P Q R : E → Polynomial ℝ} {x o : E} {t : ℝ} {m n : ℕ}

def entry (u : E → Space n) (r : ℝ) (x : E) : Polynomial ℝ :=
  ∑ i : Fin n,C (u x i/r^i.val)*X^i.val

theorem entry_family {u : E → Space n} (a : AnalyticAt ℝ u 0) (r : ℝ) :
    Family 0 (entry u r) := by
  apply family_sum (u:=fun i : Fin n => fun x => C (u x i/r^i.val)*X^i.val)
  intro i _
  have e : AnalyticAt ℝ (fun x => u x i/r^i.val) 0 := by
    simp only [div_eq_mul_inv]
    exact ((contDiff_apply ℝ ℝ i).contDiffAt.analyticAt.comp a).mul analyticAt_const
  exact (scalar_family e).mul (const_family _)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem entry_eval (u : E → Space n) (r t : ℝ) (x : E) :
    (entry u r x).eval t=read n (t/r) (u x) := by
  simp only [entry,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,read_apply,div_pow]
  apply Finset.sum_congr rfl;intro i _;rw [div_eq_mul_inv,div_eq_mul_inv];ring

end ClosedSimilarity.Preparation

#print axioms ClosedSimilarity.Preparation.probeAt_an
#print axioms ClosedSimilarity.Preparation.probeAt_small
#print axioms ClosedSimilarity.Preparation.eigen_at
#print axioms ClosedSimilarity.Preparation.entry_family
#print axioms ClosedSimilarity.Preparation.entry_eval

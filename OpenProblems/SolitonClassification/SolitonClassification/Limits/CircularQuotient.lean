import SolitonClassification.Limits.CircularContrast

/-! # Cancel the nonvanishing differential and recover the angular multiplier -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

namespace Response
open Phased

theorem recover {M f : ℕ → ℂ} {a b : ℂ} (h : Tendsto (fun n => M n*f n) atTop (𝓝 a))
    (i : Tendsto f atTop (𝓝 b)) (j : b≠0) : Tendsto M atTop (𝓝 (a/b)) := by
  apply (h.div i j).congr'
  filter_upwards [i.eventually_ne j] with n k
  exact mul_div_cancel_right₀ _ k

theorem quotient {q L : ℝ} {r c ℓ : ℕ → ℝ} {k : ℕ → Forcing} {f g : ℕ → ℝ → State}
    {D : ℝ → State} (s : q^2=3*γ)
    (a : Pair r c f g (circle q)) (v : LinearPeriod (circle q) L D)
    (b : ∀ t, Tendsto (fun p => Phased.gap c f g p.1 p.2) (focus t) (𝓝 (D t)))
    (i : Tendsto ℓ atTop (𝓝 L)) (j : Tendsto k atTop (𝓝 0))
    {M : ℕ → ℂ} {α : ℕ → ℝ}
    (m : ∀ n, Sample q (r n) (ℓ n) (k n) (f n) (M n) (α n))
    (h : ∀ n, Sample q (r n) (ℓ n) (k n) (g n) (M n) (α n)) :
    Tendsto M atTop (𝓝 ((L:ℂ)*factor q/(2*(q:ℂ)*Complex.I))) := by
  have d := track_limit (r:=r) j a.left
  have e := track_limit (r:=r) j a.right
  have p (x : ℝ) := state_gap (ι:=ℕ × ℝ) (l:=focus x) (z:=D x)
    (e:=fun t : ℕ × ℝ => (k t.1).1) (c:=fun t => c t.1)
    (f:=fun t => f t.1 t.2) (g:=fun t => g t.1 t.2)
    (((continuous_fst.tendsto _).comp j).comp tendsto_fst)
    (a.left.sample tendsto_fst Prod.snd) (a.right.sample tendsto_fst Prod.snd)
    (b x) (fun t => r t.1*t.2)
  obtain ⟨ν,w⟩ := record_gap a.limit (fun n => (m n).continuous) d k
    (fun n => (h n).continuous) e (c:=c) (D:=D) p
  have t := drift_gap (ν:=ν) (c:=c) v s (fun n => (m n).regular) (fun n => (h n).regular)
    a.limit i (record_limit a.limit (fun n => (m n).continuous) d j)
    (record_limit a.limit (fun n => (h n).continuous) e j) w
  simp only [fun n => (m n).change,fun n => (h n).change,← mul_sub,← mul_smul_comm] at t
  have a₀ := (b 0).comp (tendsto_id.prodMk (tendsto_const_nhds (x:=(0:ℝ))))
  have r := anchor_gap s (ε:=fun n => (k n).1) (c:=c)
    ((continuous_fst.tendsto _).comp j)
    (a.left.sample tendsto_id (fun _ => 0)) (a.right.sample tendsto_id (fun _ => 0))
    (z:=D 0) a₀
  have y := recover (M:=M) t r (anchor_active s v)
  rw [←mul_assoc,mul_div_mul_right _ _ (active v s)] at y
  exact y

end Response

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Response.recover
#print axioms ClosedSimilarity.Limits.Selected.Response.quotient

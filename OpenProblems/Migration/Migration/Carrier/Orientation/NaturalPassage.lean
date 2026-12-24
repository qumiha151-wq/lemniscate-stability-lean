import Migration.Carrier.Orientation.EmbeddedInterval

/-! # The natural switch and its embedded long phase in physical time -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Orientation

section
open Modulation
variable {f g : ℝ → ℂ} {x y s u t a b c K M : ℝ} {n j : ℕ}
open Junction ArcGauge NormalFlow
variable {X Y : ℝ → ℝ → ℂ} {γ : ℝ → ℂ} {ν : ℂ} {B S L ε r : ℝ}
open Orbit Release Departure Reconstruction Macroscopic Comparison
variable {α : ℝ} {ζ : ℂ}
open Degree
variable {A r₀ F G τ μ : ℝ} {P X₀ U : Comparison.Sequence}
  {D : Branch} {W : Background Y A 0}

def duration (α : ℝ) : ℝ := -α/(3*stress*drift^3)

theorem duration_pos (h : α<0) : 0 < duration α :=
  div_pos (neg_pos.mpr h) (mul_pos (mul_pos (by norm_num) stress_pos)
    (pow_pos drift_pos _))

theorem time_identity (h : 0<n) (α : ℝ) :
    realTime n (α / TwoModes.rate n) = -(duration α / (n:ℝ)^2) := by
  unfold realTime TwoModes.rate PhaseLinear.speed clockFactor zoom duration
  rw [Int.cast_natCast]
  have a := stress_pos
  have b := drift_pos
  field_simp

/-- Normalize the *same* initial period at every intermediate time. -/
theorem embedded_history (h : 0<n) (i : α∈Ioo A 0) (p : 0<μ)
    (z : ∀ t∈Ioo (A / TwoModes.rate n) (0 / TwoModes.rate n),
      SimpleAt (positivePart P n t) n μ)
    (e : Immersion (realTime n (α / TwoModes.rate n)) 0 (actual n (P n))) :
    ∀ t∈Ico (realTime n (α / TwoModes.rate n)) 0,
      Gap.Embedded (actual n (P n) t) := by
  intro t o
  have f : 0 < (n:ℤ) := by exact_mod_cast h
  have k := pow_pos (zoom_pos f) 4
  have a : α/TwoModes.rate n ≤ t*zoom n^4 := (div_le_iff₀ k).mp o.1
  have r := (observation h i).1
  have b := z (t*zoom n^4) ⟨r.1.trans_le a,by
    rw [zero_div]
    exact mul_neg_of_neg_of_pos o.2 k⟩
  have v := Ico_subset_Icc_self o
  refine ⟨e.closed _ v,(e.space v).of_le (by decide),μ/drift,div_pos p drift_pos,?_⟩
  have l := actual_eq f (P n) (t*zoom n^4)
  rw [realTime,mul_div_cancel_right₀ _ k.ne',reduce_nat] at l
  have g := b.chord
  rw [Int.cast_natCast] at g
  rw [l]
  exact Gap.normalize_chord (by positivity) g

end

/-! ## Track the same simple history all the way to its observation after release -/

section
open Modulation
variable {f g : ℝ → ℂ} {x y s u t a b c K M : ℝ} {n j : ℕ}
open Junction ArcGauge NormalFlow
variable {X Y : ℝ → ℝ → ℂ} {γ : ℝ → ℂ} {ν : ℂ} {B S L ε r : ℝ}
open Orbit Release Departure Reconstruction Macroscopic Comparison
variable {α : ℝ} {ζ : ℂ}
open Degree
variable {A r₀ F G τ μ : ℝ} {P X₀ U : Comparison.Sequence}
  {D : Branch} {W : Background Y A 0}
open Corrector
variable {Z : ℝ → ℝ → ℂ}

theorem long_passage (i₁ : 0<μ) (j₁ : SimplePhase (positivePart P) A 0 μ)
    (v : Linked D W r 9 X₀ P U F G) (d : Traced A 10 P)
    (w : Forward Z) (i : Z 0 = D.trajectory r 0) (m : Relaxation (Y 0) Z)
    (s : 0 < S) (b : Benchmark S X) (e : X 0 = Y 0)
    (a : α ∈ Ioo A 0) (h : InjOn (Y α) (Ico 0 (2*π)))
    (p : ‖ν‖ = 1) (g : B*(Repeat.length (Y α)/drift) < Gap.gap ν (Y α) (X S)) :
    ∃ τ : ℝ, 0<τ ∧ ∀ᶠ n : ℕ in atTop, ∃ H,
      let b := realTime n τ
      let a := -(duration α / (n:ℝ)^2)
      H a=initialCurve P α n ∧ Passage ν B a b (b+S) H ∧
      ∀ t∈Ico a 0, Gap.Embedded (H t) := by
  have y := v.original.paired
  have j : S ∈ Icc 0 S := right_mem_Icc.mpr s.le
  obtain ⟨l,δ,c,q⟩ := y.strict_margin a h p
    (smooth_slice (b.regular.smooth S j)).continuous g
  obtain ⟨t,η,z,k,o⟩ := continue_regular v w i m s.le b e c
  refine ⟨t,z,?_⟩
  filter_upwards [q,tendsto_natCast_atTop_atTop.eventually o,v.original.runs,
    (y.start_slice a h).1,tendsto_natCast_atTop_atTop.eventually d,j₁] with n q₀ o₀ r₀ h₀ d₀ j₂
  have n₀ := r₀.1.n
  have j₀ := (observation (by exact_mod_cast n₀ : 0 < n) a).1.1.le
  have u₀ := pow_pos (zoom_pos n₀) 4
  let τ := α/TwoModes.rate n
  rw [← initialCurve_eq] at h₀
  have n₁ : 0<n := by exact_mod_cast n₀
  have t₁ : realTime n τ < 0 :=
    div_neg_of_neg_of_pos (div_neg_of_neg_of_pos a.2 (TwoModes.rate_pos n₀)) u₀
  have t₂ : 0 < realTime n t := div_pos z u₀
  obtain ⟨T,V,i₀,m₀,b₀⟩ := o₀ 0 (by simpa using k.le)
  have f := restrict_orbit r₀.2.total j₀
  have t₀ := (d₀.restrict j₀ le_rfl).lower (by decide : 5 ≤ 10)
  have u := build_triple n₀ z f t₀ h₀ i₀ m₀ b₀
  obtain ⟨w₁,w₂,w₃⟩ := u.assemble t₁ t₂ s
  have l₀ := w₂.trans (actual_eq n₀ (P n) τ)
  refine ⟨assemble (realTime n t) (actual n (P n)) (actual n T) V,?_⟩
  dsimp only
  rw [← time_identity n₁]
  refine ⟨l₀,⟨w₁,w₁.free,l,δ,c,?_⟩,?_⟩
  · rw [w₃,w₂,actual_eq n₀]
    exact (q₀ _ (i₀.last.space S j).continuous (i₀.last.near j)).1
  intro x r
  rw [assemble,if_pos r.2.le]
  exact embedded_history n₁ a i₁ j₂ u.first.immersion x r

end

/-! ## A switch whose entire regular phase has positive orientation -/

section
open Degree
variable {X : ℝ → ℂ} {x y h d u t τ : ℝ}
open SlowHeat EvenHeat.Background
variable {H : ℝ → ℝ}
open MaterialPhase MaterialPhase.Chart
variable {Φ : Correction.Fields}
open NormalFlow MatchedFlow

theorem on_history (h : Interior Φ) (r : τ<0)
    (v : NormalFlow.History (flow Φ τ) t) : Turns (flow Φ τ t) 1 := by
  by_cases e : t∈times Φ τ
  · obtain ⟨s,i,rfl⟩ := e
    exact material h r i
  obtain ⟨A,ε,p,d,_,_,_,i⟩ := v
  have a : t∈Icc (A-ε) (0+ε) :=
    ⟨(sub_lt_self _ p).le.trans i.1.le,i.2.le.trans (le_add_of_nonneg_right p.le)⟩
  have k : deriv (flow Φ τ t) 0 ≠ 0 := d.regular _ a 0
  rw [flow,if_neg e] at k
  simp at k

theorem positive_switch :
    ∃ Y X S, Switch Complex.I 0 Y X S ∧
      ∀ α, NormalFlow.History Y α → Turns (Y α) 1 := by
  obtain ⟨A⟩ := Pulse.Envelope.exists_envelope
  obtain ⟨F,_⟩ := Pulse.build A
  have a : (0:ℝ)<1/10000 := by norm_num
  have u : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  obtain ⟨n,e,w,l,p⟩ := (Nat.frequently_even.and_eventually
    ((paired F a le_rfl).and ((u.eventually (eventually_window F a le_rfl)).and
      (WeightedOval.ordinary_at_horizon F a le_rfl)))).exists
  obtain ⟨S,d,Φ,z,_,g,r⟩ := w e
  obtain ⟨τ,k,G,Z,y,v,s⟩ := (eventually_mem_nhdsWithin.and r).exists
  have i := z.height.angle (show τ<0 from k)
  have b : Start F (1/10000) n S (Φ.y τ) G Z :=
    ⟨e,d,l,i,smooth_remainder l i y,g τ (le_of_lt k),y,v⟩
  obtain ⟨W,m⟩ := s _ p.1 (p.2 S _ G Z b)
  exact ⟨_,W,_,m,fun _ h => on_history z k h⟩

end

end Orientation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Orientation.duration_pos
#print axioms MigrationGeometry.Carrier.Orientation.time_identity
#print axioms MigrationGeometry.Carrier.Orientation.embedded_history
#print axioms MigrationGeometry.Carrier.Orientation.long_passage
#print axioms MigrationGeometry.Carrier.Orientation.on_history
#print axioms MigrationGeometry.Carrier.Orientation.positive_switch

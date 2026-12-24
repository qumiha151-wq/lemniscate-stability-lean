import Migration.Carrier.Orientation.NaturalPassage

/-! # One family realizing the signed turning, time and energy estimates -/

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
variable {τ ρ : ℝ}

def elapsed (α : ℝ) (n : ℕ) := (duration α-Gap.tolerance n)/(n:ℝ)^2

def correction (τ : ℝ) (n : ℕ) := (τ/drift^4)/(n:ℝ)^2

theorem cycle_time (h : 0<n) (τ : ℝ) :
    (n:ℝ)^2 * realTime n τ = correction τ n := by
  unfold correction realTime zoom
  rw [Int.cast_natCast]
  have i := drift_pos
  field_simp

theorem tolerance_limit : Tendsto Gap.tolerance atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem elapsed_limit (α : ℝ) :
    Tendsto (fun n : ℕ => (n:ℝ)^2*elapsed α n) atTop (𝓝 (duration α)) := by
  have k := tendsto_const_nhds (x:=duration α) |>.sub tolerance_limit
  rw [sub_zero] at k
  apply k.congr'
  filter_upwards [eventually_gt_atTop 0] with n h
  exact (mul_div_cancel₀ _ (by positivity : (n:ℝ)^2≠0)).symm

theorem clock_error (h : 0<n) (T S α τ : ℝ)
    (p : |T-(realTime n τ+S- -(duration α/(n:ℝ)^2))| <
      2*min (Gap.tolerance n) (Gap.tolerance n/(2*(n:ℝ)^2))) :
    |(n:ℝ)^2*(T-S)-duration α-correction τ n| < Gap.tolerance n := by
  have k : 0 < (n:ℝ)^2 := by positivity
  rw [←cycle_time h,show (n:ℝ)^2*(T-S)-duration α-(n:ℝ)^2*realTime n τ =
      (n:ℝ)^2*(T-(realTime n τ+S- -(duration α/(n:ℝ)^2))) by
        rw [sub_neg_eq_add,mul_sub,mul_sub,mul_add,mul_div_cancel₀ _ k.ne']
        ring,abs_mul,abs_of_pos k]
  have v := mul_le_mul_of_nonneg_left
    (min_le_right (Gap.tolerance n) (Gap.tolerance n/(2*(n:ℝ)^2))) (by norm_num : (0:ℝ)≤2)
  exact ((mul_lt_mul_of_pos_left (p.trans_le v) k)).trans_eq (by field_simp)

end

/-! ## One physical flow simultaneously realizes all the estimates -/

section
open Modulation
variable {f g : ℝ → ℂ} {x y s u t a b c K M : ℝ} {n j : ℕ}
open Junction ArcGauge NormalFlow
variable {X Y : ℝ → ℝ → ℂ} {γ : ℝ → ℂ} {ν : ℂ} {B S L ε r : ℝ}
open Orbit Release Departure Reconstruction Macroscopic Comparison
variable {α : ℝ} {ζ : ℂ}
open Degree
variable {τ ρ : ℝ}

structure Observation (ν : ℂ) (B r T : ℝ) (F : ℝ → ℝ → ℂ) : Prop where
  time : r∈Ioo 0 T
  law : Gap.Evolution Gap.freeSpeed T F
  simple : ∀ t∈Icc 0 r, Gap.Embedded (F t)
  turns : ∀ t∈Icc 0 T, Turns (F t) 1
  gap : B*Repeat.length (F 0) < Gap.gap ν (F 0) (F T)

theorem realize {U : ℝ → ℝ → ℂ} (h : 0<n) (z : Gap.tolerance n < duration α)
    (p : Passage ν B (-(duration α/(n:ℝ)^2)) (realTime n τ) (realTime n τ+S) U)
    (j : Turns (U (-(duration α/(n:ℝ)^2))) 1)
    (q : ∀ t∈Ico (-(duration α/(n:ℝ)^2)) 0, Gap.Embedded (U t)) :
    ∃ T F, Observation ν B (elapsed α n) T F ∧
      |Repeat.length (F 0)-Repeat.length (U (-(duration α/(n:ℝ)^2)))| < Gap.tolerance n ∧
      |Repeat.energy (F 0)-Repeat.energy (U (-(duration α/(n:ℝ)^2)))| < Gap.tolerance n ∧
      |(n:ℝ)^2*(T-S)-duration α-correction τ n| < Gap.tolerance n := by
  have k : 0 < (n:ℝ)^2 := by positivity
  have v : 0 < Gap.tolerance n := by unfold Gap.tolerance; positivity
  have a : 0 < min (Gap.tolerance n) (Gap.tolerance n/(2*(n:ℝ)^2)) := by positivity
  obtain ⟨T,F,l,δ,u,y,m,w,t,e,g,d,f⟩ := measured p j q a (elapsed α n)
    (neg_lt_neg ((div_lt_div_iff_of_pos_right k).mpr (sub_lt_self _ v)))
    (div_pos (sub_pos.mpr z) k)
  exact ⟨_,_,⟨u,m,e,t,(lt_add_of_pos_right _ y).trans w.strict⟩,
    (lt_min_iff.mp g).1,(lt_min_iff.mp d).1,clock_error h T S α τ f⟩

end

/-! ## Selection of physical solutions preserving all three limits -/

section
open Modulation
variable {f g : ℝ → ℂ} {x y s u t a b c K M : ℝ} {n j : ℕ}
open Junction ArcGauge NormalFlow
variable {X Y : ℝ → ℝ → ℂ} {γ : ℝ → ℂ} {ν : ℂ} {B S L ε r : ℝ}
open Orbit Release Departure Reconstruction Macroscopic Comparison
variable {α : ℝ} {ζ : ℂ}
open Degree
variable {τ ρ : ℝ}

theorem selected {I : ℕ → ℝ → ℂ}
    (l : Tendsto (fun n => Repeat.length (I n)) atTop (𝓝 L))
    (e : Tendsto (fun n => Repeat.energy (I n)/(n:ℝ)^2) atTop (𝓝 ρ))
    (r : ∀ᶠ n in atTop, ∃ T F, Observation ν B (elapsed α n) T F ∧
      |Repeat.length (F 0)-Repeat.length (I n)| < Gap.tolerance n ∧
      |Repeat.energy (F 0)-Repeat.energy (I n)| < Gap.tolerance n ∧
      |(n:ℝ)^2*(T-S)-duration α-correction τ n| < Gap.tolerance n) :
    ∃ (T : ℕ → ℝ) (F : ℕ → ℝ → ℝ → ℂ),
      (∀ᶠ n in atTop, Observation ν B (elapsed α n) (T n) (F n)) ∧
      Tendsto (fun n => Repeat.length (F n 0)) atTop (𝓝 L) ∧
      Tendsto (fun n => Repeat.energy (F n 0)/(n:ℝ)^2) atTop (𝓝 ρ) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^2*(T n-S)) atTop (𝓝 (duration α)) := by
  obtain ⟨N,k⟩ := eventually_atTop.mp r
  choose! T F z using k
  have y := eventually_atTop.mpr ⟨N,z⟩
  have a := Gap.small (f:=fun n => Repeat.length (F n 0)-Repeat.length (I n))
    (y.mono fun _ h => h.2.1)
  have b := Gap.small (f:=fun n => Repeat.energy (F n 0)-Repeat.energy (I n))
    (y.mono fun _ h => h.2.2.1)
  have c := Gap.small (f:=fun n : ℕ => (n:ℝ)^2*(T n-S)-duration α-correction τ n)
    (y.mono fun _ h => h.2.2.2)
  have d : Tendsto (correction τ) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop InitialEnergy.squares
  refine ⟨T,F,y.mono (fun _ h => h.1),?_,?_,?_⟩
  · simpa only [zero_add,sub_add_cancel] using a.add l
  · simpa only [zero_add,sub_div,sub_add_cancel] using
      (b.div_atTop InitialEnergy.squares).add e
  simpa only [zero_add,sub_add_cancel] using
    (c.add d).add_const (duration α)

end

/-! ## Simultaneous turning, observation time, embedded phase duration and initial energy -/

section
open Modulation
variable {f g : ℝ → ℂ} {x y s u t a b c K M : ℝ} {n j : ℕ}
open Junction ArcGauge NormalFlow
variable {X Y : ℝ → ℝ → ℂ} {γ : ℝ → ℂ} {ν : ℂ} {B S L ε r : ℝ}
open Orbit Release Departure Reconstruction Macroscopic Comparison
variable {α : ℝ} {ζ : ℂ}
open Degree
variable {τ ρ : ℝ}

theorem on_switch (d : Switch ν ζ Y X S) (h : NormalFlow.History Y α)
    (m : Turns (Y α) 1)
    (g : B*(Repeat.length (Y α)/drift) < Gap.gap ν (Y α) (X S)) :
    ∃ (T : ℕ → ℝ) (F : ℕ → ℝ → ℝ → ℂ),
      (∀ᶠ n in atTop, Observation ν B (elapsed α n) (T n) (F n)) ∧
      Tendsto (fun n => Repeat.length (F n 0)) atTop (𝓝 (Repeat.length (Y α)/drift)) ∧
      Tendsto (fun n => Repeat.energy (F n 0)/(n:ℝ)^2) atTop
        (𝓝 (Repeat.coefficient (deriv (Y α)))) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^2*(T n-S)) atTop (𝓝 (duration α)) := by
  obtain ⟨A,ρ,k,j,y,v,q,i⟩ := h
  obtain ⟨D,o⟩ := d.cell
  obtain ⟨W⟩ := prepare k (i.1.trans i.2) j y v
  obtain ⟨_,_,_,_,_,p,w⟩ := traced_projection D W 9 q
  obtain ⟨_,r,_,X₀,P,U,z,l,o₁⟩ := (o.and_eventually w).exists
  obtain ⟨Z,b₀,b₁,b₂⟩ := r
  obtain ⟨τ,_,f⟩ := long_passage p o₁ z l b₀ b₁ b₂ d.duration d.ordinary
    d.start i (q α (Ioo_subset_Icc_self i)) d.unit g
  obtain ⟨a,b,_⟩ := InitialEnergy.limits (j:=8) z i
  have u := inherit_turns (InitialEnergy.matched (j:=8) z i) (y α) m
  apply selected (τ:=τ) a b
  filter_upwards [f,u,eventually_gt_atTop 0,
    tolerance_limit.eventually_lt_const (duration_pos i.2)] with n e t r₀ c
  obtain ⟨H,x,h₀,h₁⟩ := e
  have j : Turns (H (-(duration α/(n:ℝ)^2))) 1 := by
    have k := h₀.initial.per
    rw [x,initialCurve_eq] at k ⊢
    exact t k
  rw [←x]
  exact realize r₀ c h₀ j h₁

end

/-! ## Natural orientation and a quantitative initial interval on actual migrating loops -/

section
open Modulation
variable {f g : ℝ → ℂ} {x y s u t a b c K M : ℝ} {n j : ℕ}
open Junction ArcGauge NormalFlow
variable {X Y : ℝ → ℝ → ℂ} {γ : ℝ → ℂ} {ν : ℂ} {B S L ε r : ℝ}
open Orbit Release Departure Reconstruction Macroscopic Comparison
variable {α : ℝ} {ζ : ℂ}
open Degree
variable {τ ρ : ℝ}

/-- One reference switch suffices for all gap ratios. The signs are those of
the constructed curves, without orientation reversal or a covering map. -/
theorem reference :
    ∃ Y X S, Switch Complex.I 0 Y X S ∧ ∀ B : ℝ,
      ∃ (α : ℝ) (T : ℕ → ℝ) (F : ℕ → ℝ → ℝ → ℂ),
        NormalFlow.History Y α ∧ Turns (Y α) 1 ∧ α<0 ∧
        (∀ᶠ n in atTop, Observation Complex.I B (elapsed α n) (T n) (F n)) ∧
        Tendsto (fun n => Repeat.length (F n 0)) atTop (𝓝 (Repeat.length (Y α)/drift)) ∧
        Tendsto (fun n => Repeat.energy (F n 0)/(n:ℝ)^2) atTop
          (𝓝 (Repeat.coefficient (deriv (Y α)))) ∧
        Tendsto (fun n : ℕ => (n:ℝ)^2*(T n-S)) atTop (𝓝 (duration α)) := by
  obtain ⟨Y,X,S,d,u⟩ := positive_switch
  refine ⟨Y,X,S,d,fun B => ?_⟩
  obtain ⟨α,h,o⟩ := d.shrink.choose d.unit d.above B
  obtain ⟨T,F,p⟩ := on_switch d h (u α h) o
  have a : α<0 := by obtain ⟨_,_,_,_,_,_,_,i⟩ := h; exact i.2
  exact ⟨_,_,_,h,u _ h,a,p⟩

/-- The scale of a guaranteed interval of simplicity is inverse quadratic
in the carrier count. This gives no upper bound for the first self-contact. -/
theorem natural_family :
    ∃ S : ℝ, 0<S ∧ ∀ B : ℝ,
      ∃ (L K D : ℝ) (r T : ℕ → ℝ) (F : ℕ → ℝ → ℝ → ℂ),
        0<L ∧ 0<K ∧ 0<D ∧
        (∀ᶠ n in atTop, Observation Complex.I B (r n) (T n) (F n)) ∧
        Tendsto (fun n => Repeat.length (F n 0)) atTop (𝓝 L) ∧
        Tendsto (fun n => Repeat.energy (F n 0)/(n:ℝ)^2) atTop (𝓝 K) ∧
        Tendsto (fun n : ℕ => (n:ℝ)^2 * r n) atTop (𝓝 D) ∧
        Tendsto (fun n : ℕ => (n:ℝ)^2 * (T n-S)) atTop (𝓝 D) ∧
        Tendsto T atTop (𝓝 S) ∧
        Tendsto (fun n => Repeat.energy (F n 0)*r n) atTop (𝓝 (K*D)) := by
  obtain ⟨Y,X,S,d,w⟩ := reference
  refine ⟨S,d.duration,fun B => ?_⟩
  obtain ⟨α,T,F,h,_,a,v,l,e,t⟩ := w B
  have z := InitialEnergy.positive_length h
  have y := InitialEnergy.coefficient_floor h
  have p := mul_pos (mul_pos stress_pos drift_pos) (by positivity : 0<(2*π)^2)
  have k := pos_of_mul_pos_left (p.trans_le y) z.le
  refine ⟨_,_,_,elapsed α,T,F,z,k,duration_pos a,v,l,e,elapsed_limit α,t,?_,?_⟩
  · have g := (t.div_atTop InitialEnergy.squares).add_const S
    rw [zero_add] at g
    apply g.congr'
    filter_upwards [eventually_gt_atTop 0] with n u
    rw [mul_div_cancel_left₀ _ (by positivity : (n:ℝ)^2≠0),sub_add_cancel]
  · apply (e.mul (elapsed_limit α)).congr'
    filter_upwards [eventually_gt_atTop 0] with n u
    rw [←mul_assoc,div_mul_cancel₀ _ (by positivity : (n:ℝ)^2≠0)]

end

end Orientation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Orientation.cycle_time
#print axioms MigrationGeometry.Carrier.Orientation.elapsed_limit
#print axioms MigrationGeometry.Carrier.Orientation.clock_error
#print axioms MigrationGeometry.Carrier.Orientation.realize
#print axioms MigrationGeometry.Carrier.Orientation.selected
#print axioms MigrationGeometry.Carrier.Orientation.on_switch
#print axioms MigrationGeometry.Carrier.Orientation.reference
#print axioms MigrationGeometry.Carrier.Orientation.natural_family

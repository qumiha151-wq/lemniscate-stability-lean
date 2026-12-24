import Migration.Carrier.MinimumHeight.MeanHeight
import Migration.Carrier.MinimumHeight.LocalRetention

/-! # A point near the mean level at the observation time -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace MinimumHeight

section
open LengthFrame RelativeGraph
variable {N δ κ x y z d a b u q w r s c v m : ℝ}
variable {γ : ℝ → ℂ} {p : ℂ}
variable {f g : ℝ → ℝ} {C D U B : ℝ}
open SlowHeat SlowHeat.Parameters
variable {S : Band} {G : ℝ → ℝ} {e : ℝ}
open MatchedFlow MaterialPhase
variable {n : ℕ} {F : Pulse.Family} {H : ℝ → ℝ} {Z : ℝ → ℝ → ℂ}
open NormalFlow
open WeightedOval Modulation EvenHeat
variable {T t : ℝ}
variable (h : Outline γ F C N δ T z f g)
include h

theorem tall (i : |sin q|≤Lift.width N) (u : δ^4*(c-N*z)≤5/2) :
    Lift.rise N/2 ≤ N*(f q-c/N) := by
  have k := h.limits
  have p := k.large
  have s := k.small
  have l : N * Lift.size N = Lift.rise N := by
    rw [Lift.size_eq p,mul_div_cancel₀ _ p.ne']
  have d := k.geom.cost (by decide : 0<46) (by norm_num : (24:ℝ)≤2560000)
  have a := (mul_le_mul_of_nonneg_left (neg_le_abs (g q)) p.le).trans (h.rest q)
  rw [(h.tip i).eq_of_nhds,mul_sub,mul_div_cancel₀ _ p.ne',mul_add,mul_add,l]
  apply (mul_le_mul_iff_right₀ (pow_pos s 4)).mp
  linarith only [u,d,k.geom.raised,mul_le_mul_of_nonneg_left a (pow_pos s 4).le]

theorem translated_bounds (u : δ^4*(c-N*z)≤5/2) :
    Bounds (lower γ c) N δ (Parameters.peak N) := by
  have y := data_shift h.height c
  have k := h.limits
  have a := peak_pos k.large
  refine ⟨y.toShape,a,k.geom.tiny,fun q => ?_⟩
  rcases le_total (Lift.width N) |sin q| with i|i
  · left
    obtain ⟨v,_,b⟩ := invariants γ c
    rw [Middle,v,b]
    exact h.middle i
  right
  apply y.constant_cap (a:=z+Lift.size N-c/N) a h.error k.geom.high.le
    (tall h i u) k.geom.turns
  filter_upwards [h.tip i] with x j
  rw [j]
  ring

theorem exterior (u : δ^4*(c-N*z)≤5/2)
    (k : p.im=c) (r : δ^4*‖γ q-p‖≤2) : Lift.width N≤|sin q| := by
  by_contra! i
  have g : N*(f q-c/N) ≤ ‖γ q-p‖ := by
    rw [mul_sub,mul_div_cancel₀ _ h.height.pos.ne',←h.height.imag,←k,←Complex.sub_im]
    exact (le_abs_self _).trans (Complex.abs_im_le_norm _)
  exact h.limits.geom.high.not_ge ((mul_le_mul_of_nonneg_left
    ((tall h i.le u).trans g) (by positivity : 0≤δ^4)).trans r)

end

/-! ## A terminal point remains near any low initial point of the two sheets -/

section
open LengthFrame RelativeGraph
variable {N δ κ x y z d a b u q w r s c v m : ℝ}
variable {γ : ℝ → ℂ} {p : ℂ}
variable {f g : ℝ → ℝ} {C D U B : ℝ}
open SlowHeat SlowHeat.Parameters
variable {S : Band} {G : ℝ → ℝ} {e : ℝ}
open MatchedFlow MaterialPhase
variable {n : ℕ} {F : Pulse.Family} {H : ℝ → ℝ} {Z : ℝ → ℝ → ℂ}
open NormalFlow
open WeightedOval Modulation EvenHeat
variable {T t : ℝ}
variable (h : Outline γ F C N δ T z f g)
include h

theorem weighted (b : δ^4*(p.im-N*z)≤5/2) :
    localBending γ (δ^4) p≤δ^18 ∧ δ^5*localLength γ (δ^4) p≤1 := by
  let z₀ := p-(p.im:ℂ)*Complex.I
  have a : z₀.im ≤ 0 := by simp [z₀]
  have u := translated_bounds h b
  have m : LengthFrame.window (lower γ p.im) (δ^4) z₀ = LengthFrame.window γ (δ^4) p := by
    funext q
    rw [LengthFrame.window,LengthFrame.window,lower,show γ q - (p.im:ℂ)*Complex.I - z₀=γ q-p by unfold z₀; abel]
  obtain ⟨i,_,j⟩ := invariants γ p.im
  have e := u.energy a
  have l := u.length a
  unfold localBending at e ⊢
  unfold localLength at l ⊢
  rw [m,i,j] at e
  rw [m,i] at l
  exact ⟨e,l⟩

theorem occupied (d : Collar.Forward γ Z) (q : ℝ) (b : δ^4*((γ q).im-N*z)≤1/2) :
    ∃ y, δ^4*‖Z T y-γ q‖≤2 ∧ δ^4*((Z T y).im-N*z)≤5/2 := by
  obtain ⟨e,l⟩ := weighted h (p:=γ q) (by linarith only [b])
  have k := h.limits.geom
  obtain ⟨y,i⟩ := persists d k.duration k.tiny k.time e l
  refine ⟨y,i,?_⟩
  have j := (le_abs_self _).trans (Complex.abs_im_le_norm (Z T y-γ q))
  rw [Complex.sub_im] at j
  linarith only [b,i,mul_le_mul_of_nonneg_left j (by positivity : 0≤δ^4)]

end

/-! ## A constant comparison graph beyond the raised tip and outside the pulse -/

section
open LengthFrame RelativeGraph
variable {N δ κ x y z d a b u q w r s c v m : ℝ}
variable {γ : ℝ → ℂ} {p : ℂ}
variable {f g : ℝ → ℝ} {C D U B : ℝ}
open SlowHeat SlowHeat.Parameters
variable {S : Band} {G : ℝ → ℝ} {e : ℝ}
open MatchedFlow MaterialPhase
variable {n : ℕ} {F : Pulse.Family} {H : ℝ → ℝ} {Z : ℝ → ℝ → ℂ}
open NormalFlow
open WeightedOval Modulation EvenHeat
variable {T t : ℝ}

def flat (z : ℝ) (_ _ : ℝ) := z

theorem flat_deriv (z : ℝ) (j : ℕ) (t x : ℝ) :
    spatial (flat z) j t x = if j=0 then z else 0 :=
  iteratedDeriv_const

theorem flat_trial (z : ℝ) : Trial (flat z) := by
  constructor
  · intro j
    simp only [Stress.Joint,flat_deriv]
    exact continuous_const
  · intro j t x
    rw [show spatial (flat z) j t = _ from funext (flat_deriv z j t),flat_deriv,if_neg
      (Nat.succ_ne_zero _)]
    exact hasDerivAt_const _ _
  intro t _ x
  have p : RelativeGraph.speed (flat z) t x = 0 := by
    norm_num [RelativeGraph.speed,flat_deriv,WaveFlow.Graph.speed]
  rw [p]
  exact hasDerivAt_const _ _

theorem flat_shallow (z b : ℝ) : Shallow (flat z) b := by
  intro _ _ _ j h
  rw [flat_deriv,if_neg (show j≠0 from Nat.ne_of_gt h.1),abs_zero]
  exact sq_nonneg _

theorem clear (k : Scales N δ T) (i : sin y=δ) :
    Lift.initial N y = 0 := by
  have t := k.tiny
  have p := t.pos
  have l : 0<N := by linarith only [k.large]
  have r := Lift.width_pos l
  have b : 3*Lift.width N ≤ δ := by
    have s := k.cost (by decide : 1<100) (by norm_num : (3:ℝ)≤2560000)
    linarith only [s,k.width]
  have h := Real.sin_sq_add_cos_sq y
  rw [i] at h
  have a := pow_le_pow_left₀ (by positivity) b 2
  have z : 3 ≤ Lift.argument (Lift.width N) y := by
    rw [Lift.argument,le_div_iff₀ (by positivity)]
    nlinarith only [h,a,sq_nonneg (1-|cos y|),sq_abs (cos y),sq_nonneg (Lift.width N)]
  rw [Lift.initial,Lift.height,Lift.stop z,mul_zero]

theorem quiet (k : WeightedOval.Budget F C N δ T) (i : sin y=δ) (z u : ℝ) :
    crest F N δ z y u = N*z ∧ WeightedOval.tilt F δ y u = 0 := by
  have a := k.quiet (x:=y) (by rw [i,abs_of_pos k.small]; linarith only [k.small])
  have w := (F.absent a (δ^12) N 0).2.2.1
  simp [crest,WeightedOval.offset,carrier,WeightedOval.tilt,clear k.geom i,w,
    Pulse.Envelope.shape,F.A.off _ a]

end

/-! ## A terminal point within one comparison error of the mean shift -/

section
open LengthFrame RelativeGraph
variable {N δ κ x y z d a b u q w r s c v m : ℝ}
variable {γ : ℝ → ℂ} {p : ℂ}
variable {f g : ℝ → ℝ} {C D U B : ℝ}
open SlowHeat SlowHeat.Parameters
variable {S : Band} {G : ℝ → ℝ} {e : ℝ}
open MatchedFlow MaterialPhase
variable {n : ℕ} {F : Pulse.Family} {H : ℝ → ℝ} {Z : ℝ → ℝ → ℂ}
open NormalFlow
open WeightedOval Modulation EvenHeat
variable {T t : ℝ}
variable (h : Outline γ F C n δ T z f g)
include h

theorem witness (d : Collar.Forward γ Z) :
    ∃ q, |(Z T q).im - (n:ℝ)*z| ≤ δ^37 := by
  let y := arcsin δ
  have k := h.limits
  have j := k.geom
  have a := k.small
  have u : sin y = δ := Real.sin_arcsin (by linarith only [a]) j.tiny.unit
  have i : y∈Icc 0 π :=
    ⟨Real.arcsin_nonneg.mpr a.le,(Real.arcsin_le_pi_div_two _).trans (half_le_self pi_pos.le)⟩
  have b : δ^4*((γ y).im-(n:ℝ)*z)≤1/2 := by
    rw [h.height.imag]
    have m := h.crest_error y
    rw [(quiet k u _ _).1] at m
    have t := mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) m)
      (by positivity : 0≤δ^4)
    have v := j.cost (by decide : 0<46) (by norm_num : (12:ℝ)≤2560000)
    linarith only [t,v]
  obtain ⟨q,w,v⟩ := occupied h d y b
  rw [norm_sub_rev] at w
  obtain ⟨e,l⟩ := weighted h v
  have m : Matches γ δ (Z T q) (flat ((n:ℝ)*z)) := by
    refine ⟨e,l,flat_trial _,flat_shallow _ _,fun x s => ?_⟩
    have t := h.fits (V:=flat ((n:ℝ)*z)) i (j.thin.trans_eq u.symm)
      (fun _ => (quiet k u _ _).1.symm)
      (fun v => by rw [(quiet k u z _).2,flat_deriv]; norm_num)
      x (exterior h v rfl s) (h.nearby w s rfl)
    exact h.local_estimate t.1 t.2
  exact ⟨q,local_height d j.duration j.tiny j.time m ⟨q,rfl⟩⟩

theorem sandwich (s : Supply C δ) (d : Collar.Forward γ Z) :
    (n:ℝ)*z-5*δ^37 ≤ Gap.bottom Complex.I (Z T) ∧
      Gap.bottom Complex.I (Z T) ≤ (n:ℝ)*z+δ^37 := by
  have c := d.smooth.continuous.uncurry_left T
  obtain ⟨⟨x,_,e⟩,p⟩ := Gap.has_bottom Complex.I c
  have v (z : ℂ) : Gap.height Complex.I z=z.im := by simp [Gap.height]
  constructor
  · rw [e,v]
    exact level h s d x
  obtain ⟨q,k⟩ := witness h d
  obtain ⟨t,i,l⟩ := (d.cycle T).exists_mem_Ico period_pos q 0
  rw [zero_add] at i
  have o := p t (Ico_subset_Icc_self i)
  rw [v,←l] at o
  linarith only [o,(abs_le.mp k).2]

end

end MinimumHeight

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.MinimumHeight.tall
#print axioms MigrationGeometry.Carrier.MinimumHeight.translated_bounds
#print axioms MigrationGeometry.Carrier.MinimumHeight.exterior
#print axioms MigrationGeometry.Carrier.MinimumHeight.weighted
#print axioms MigrationGeometry.Carrier.MinimumHeight.occupied
#print axioms MigrationGeometry.Carrier.MinimumHeight.flat_trial
#print axioms MigrationGeometry.Carrier.MinimumHeight.flat_shallow
#print axioms MigrationGeometry.Carrier.MinimumHeight.clear
#print axioms MigrationGeometry.Carrier.MinimumHeight.quiet
#print axioms MigrationGeometry.Carrier.MinimumHeight.witness
#print axioms MigrationGeometry.Carrier.MinimumHeight.sandwich

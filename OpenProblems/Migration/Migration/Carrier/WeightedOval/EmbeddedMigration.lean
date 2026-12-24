import Migration.Carrier.WeightedOval.DiskMatching

/-! # An embedded loop with arbitrary free-flow gap at prescribed initial length -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace WeightedOval

section
open LengthFrame RelativeGraph
variable {N δ κ x y z d a b u q w H r s c v m : ℝ}
variable {γ : ℝ → ℂ} {p : ℂ}
variable {f g : ℝ → ℝ} {C D U B : ℝ}
open SlowHeat SlowHeat.Parameters
variable {S : Band} {G : ℝ → ℝ} {e : ℝ}
open EvenHeat
variable {ρ l T R K : ℝ}
open WaveFlow Pulse Pulse.Fold
variable {F : Pulse.Family} {n : ℕ}
variable {A : Waves} {t : ℝ} {j : ℕ}

def Supply (C δ : ℝ) :=
  ∀ b∈Icc (0:ℝ) 1, ∃ A : Waves, Graph.Estimates (δ^12*b) C A

theorem relax (h : Graph.Estimates a D A) (k : D≤C) : Graph.Estimates a C A := by
  refine ⟨h.solved,h.size.trans k,h.forcing.trans ?_⟩
  gcongr

theorem supply (F : Pulse.Family) :
    ∃ C, Profiles F C ∧ ∀ κ : ℝ, 0<κ →
      ∀ᶠ N : ℝ in atTop, Supply C (resolution N κ) := by
  obtain ⟨B,r,D,p,_,_,w⟩ := Graph.uniform
  obtain ⟨C,v,k⟩ := ((profiles F).and (eventually_ge_atTop D)).exists
  refine ⟨C,v,fun κ a => ?_⟩
  have t := (resolution_zero a).pow 12
  rw [zero_pow (by decide : 12≠0)] at t
  filter_upwards [t.eventually (gt_mem_nhds p)] with N h
  intro b d
  have u : |resolution N κ^12*b|≤r := by
    have i : 0≤resolution N κ^12 := by positivity
    rw [abs_of_nonneg (mul_nonneg i d.1)]
    exact (mul_le_of_le_one_right i d.2).trans (le_of_lt h)
  exact ⟨_,relax (w _ u).2 k⟩

theorem spatial_estimate (h : Graph.Estimates a C A) (p : 0≤t) (x : ℝ)
    (i : j∈Icc 1 4) :
    |spatial (Graph.height a A) j t x| ≤ |a| * (24*C) := by
  have k : (j.factorial:ℝ) ≤ 24 := by
    exact (Nat.cast_le.mpr (Nat.factorial_le i.2)).trans_eq (by norm_num [Nat.factorial])
  have v : fall t≤1 := by rw [fall_eq p]; exact exp_le_one_iff.mpr (by linarith)
  rw [spatial,Graph.height_space a A _ _ (show 0<j from i.1),abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact (jet_bound ..).trans (mul_le_mul
    ((mul_le_of_le_one_left (Nat.cast_nonneg _) v).trans k) h.size (norm_nonneg _)
    (by norm_num))

end

/-! ## Space derivatives after reflection and parabolic rescaling -/

section
open LengthFrame RelativeGraph
variable {N δ κ x y z d a b u q w H r s c v m : ℝ}
variable {γ : ℝ → ℂ} {p : ℂ}
variable {f g : ℝ → ℝ} {C D U B : ℝ}
open SlowHeat SlowHeat.Parameters
variable {S : Band} {G : ℝ → ℝ} {e : ℝ}
open EvenHeat
variable {ρ l T R K : ℝ}
open WaveFlow Pulse Pulse.Fold
variable {F : Pulse.Family} {n : ℕ}
variable {A : Waves} {t : ℝ} {j : ℕ}

theorem scaled_estimate (h : Graph.Estimates a C A) (p : 0≤t) (x w u z : ℝ)
    (m : 0<b) (r : b≤1) (i : j∈Icc 1 4) :
    |spatial (freeze (Graph.height a A) b w u z) j t x| ≤
      (1/b)^j*(|a| * (24*C)) := by
  rcases j with _|j
  · exact absurd i.1 (by decide)
  have k := of_periodic (Graph.motion h.solved)
  rw [k.spatial_freeze,abs_mul,abs_mul,abs_pow,abs_div,abs_neg,abs_one,abs_of_pos m]
  exact mul_le_mul (mul_le_of_le_one_left (by positivity) r)
    (spatial_estimate h (div_nonneg p (by positivity)) _ i) (abs_nonneg _) (by positivity)

theorem power_cost (v : C*δ≤1) (c : 0<C) (s : 0<δ) (w : 24*δ≤1)
    (m : δ≤b) (r : b≤1) (i : j≤4) (u : |a|≤δ^12) :
    (1/b)^j*(|a| * (24*C)) ≤ (δ^3)^2 := by
  have o := s.trans_le m
  have k : (1/b)^j ≤ (1/δ)^4 :=
    (pow_le_pow_right₀ (one_le_one_div o r) i).trans
      (pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le s m) 4)
  calc
    _ ≤ (1/δ)^4*(δ^12*(24*C)) := by gcongr
    _ = (δ^3)^2*(24*δ*(C*δ)) := by field_simp
    _ ≤ _ := mul_le_of_le_one_right (sq_nonneg _)
      (mul_le_one₀ w (by positivity) v)

end

/-! ## One formula including the zero-amplitude regions -/

section
open LengthFrame RelativeGraph
variable {N δ κ x y z d a b u q w H r s c v m : ℝ}
variable {γ : ℝ → ℂ} {p : ℂ}
variable {f g : ℝ → ℝ} {C D U B : ℝ}
open SlowHeat SlowHeat.Parameters
variable {S : Band} {G : ℝ → ℝ} {e : ℝ}
open EvenHeat
variable {ρ l T R K : ℝ}
open WaveFlow Pulse Pulse.Fold
variable {F : Pulse.Family} {n : ℕ}
variable {A : Waves} {t : ℝ} {j : ℕ}

def reference (F : Pulse.Family) (N δ z y : ℝ) (A : Waves) :=
  freeze (Graph.height (δ^12*F.A.shape y) A) (sin y) (N*y) (N*cos y) (offset F N δ z y)

theorem reference_trial (m : 0<sin y)
    (h : Graph.Estimates (δ^12*F.A.shape y) C A) (N z : ℝ) :
    Trial (reference F N δ z y A) :=
  (of_periodic (Graph.motion h.solved)).rescale m.ne' _ _ _

theorem reference_start (F : Pulse.Family) (N δ z y : ℝ) (A : Waves) (x : ℝ) :
    reference F N δ z y A 0 x = crest F N δ z y (phaseAt N y x) := by
  rw [reference,freeze,zero_div,Graph.height_start,crest,phaseAt,carrier]
  ring

theorem reference_slope (m : 0<sin y)
    (h : Graph.Estimates (δ^12*F.A.shape y) C A) (N z x : ℝ) :
    spatial (reference F N δ z y A) 1 0 x = -tilt F δ y (phaseAt N y x) := by
  have k := of_periodic (Graph.motion h.solved)
  rw [reference,k.spatial_freeze _ _ _ _ 0,zero_div,spatial,iteratedDeriv_one,
    show Graph.height (δ^12*F.A.shape y) A 0 = _ from funext (Graph.height_start _ _)]
  have v : Differentiable ℝ initialShape := wave_smooth.differentiable (by simp)
  rw [deriv_const_mul _ (v _),tilt,phaseAt]
  norm_num
  field_simp

namespace Budget
variable (h : Budget F C N δ T)
include h

theorem shallow (i : y∈Icc 0 π) (m : 0<sin y)
    (g : Graph.Estimates (δ^12*F.A.shape y) C A) (z : ℝ) :
    Shallow (reference F N δ z y A) (δ^3) := by
  intro t p x j r
  have s := h.small
  have b := sin_le_one y
  apply (scaled_estimate g p x (N*y) (N*cos y) (offset F N δ z y) m b r).trans
  rcases le_total δ (sin y) with a|a
  · have v := F.A.bounded i
    apply power_cost (by linarith only [h.cost] : C*δ≤1) h.pos s
      (by linarith only [h.geom.tiny.small,s]) a b r.2
    rw [abs_of_nonneg (mul_nonneg (by positivity) v.1)]
    exact mul_le_of_le_one_right (by positivity) v.2
  have l := h.quiet (show |sin y|≤2*δ by rw [abs_of_pos m];linarith only [a,s])
  rw [Envelope.shape,F.A.off _ l]
  simp only [mul_zero,abs_zero,zero_mul]
  positivity

end Budget

end

/-! ## The exact gain covers the cubic loss at the same angle -/

section
open LengthFrame RelativeGraph
variable {N δ κ x y z d a b u q w H r s c v m : ℝ}
variable {γ : ℝ → ℂ} {p : ℂ}
variable {f g : ℝ → ℝ} {C D U B : ℝ}
open SlowHeat SlowHeat.Parameters
variable {S : Band} {G : ℝ → ℝ} {e : ℝ}
open EvenHeat
variable {ρ l T R K : ℝ}
open WaveFlow Pulse Pulse.Fold
variable {F : Pulse.Family} {n : ℕ}
variable {A : Waves} {t : ℝ} {j : ℕ}
namespace Budget
variable (h : Budget F C N δ T)
include h

theorem negligible {j : ℕ} (u : 38≤j) : C*δ^j≤δ^37 := by
  have c := h.pos
  have k := h.small
  have v : C*δ≤1 := by linarith only [h.cost]
  linear_combination C*h.geom.power u + δ^37*v

theorem gain_lower (y : ℝ) :
    sin y*((δ^12*F.A.shape y)^3/12)-δ^37 ≤ F.gain (δ^12) y/2 := by
  have s := h.small
  have k := h.profile.fifth _ h.gain y
  rw [abs_of_nonneg (pow_nonneg s.le _),←pow_mul δ 12 5,Envelope.weight] at k
  have u := (abs_le.mp (k.trans (h.negligible (by decide : 38≤12*5)))).1
  linarith only [u,pow_pos s 37]

theorem late_decay (m : 0<sin y) :
    exp (-(T/sin y^4)/2) ≤ δ^60 := by
  have u := pow_le_one₀ m.le (sin_le_one y) (n:=4)
  have v := h.geom.duration
  have i : T≤T/sin y^4 :=
    (le_div_iff₀ (by positivity)).mpr (mul_le_of_le_one_right v.le u)
  rw [←h.geom.decay,exp_le_exp]
  linarith only [i]

theorem loss (i : y∈Icc 0 π) (m : 0<sin y)
    (g : Graph.Estimates (δ^12*F.A.shape y) C A) (x : ℝ) :
    -(δ^12*F.A.shape y)^3/12-2*δ^37 ≤
      Graph.height (δ^12*F.A.shape y) A (T/sin y^4) x := by
  have s := h.small
  have p := h.geom.duration
  have c := h.pos
  apply le_trans _ (g.floor (by positivity) (F.A.bounded i) x (by positivity))
  have t := mul_le_mul_of_nonneg_left (h.late_decay m) (by positivity : 0≤C*δ^12)
  linarith only [t,h.negligible (by decide : 38≤60),h.negligible (by decide : 38≤72)]

theorem balance (i : y∈Icc 0 π) (m : 0<sin y)
    (g : Graph.Estimates (δ^12*F.A.shape y) C A) (x : ℝ) :
    -3*δ^37 ≤ F.gain (δ^12) y/2 +
      sin y*Graph.height (δ^12*F.A.shape y) A (T/sin y^4) x := by
  have s := h.small
  have d := mul_le_mul_of_nonneg_left (h.loss i m g x) m.le
  linarith only [d,h.gain_lower y,
    mul_le_mul_of_nonneg_right (sin_le_one y) (pow_nonneg s.le 37)]

end Budget

end

/-! ## Strict positivity for the ordinary evolution -/

section
open LengthFrame RelativeGraph
variable {N δ κ x y z d a b u q w H r s c v m : ℝ}
variable {γ : ℝ → ℂ} {p : ℂ}
variable {f g : ℝ → ℝ} {C D U B : ℝ}
open SlowHeat SlowHeat.Parameters
variable {S : Band} {G : ℝ → ℝ} {e : ℝ}
open EvenHeat
variable {ρ l T R K : ℝ}
open WaveFlow Pulse Pulse.Fold
variable {F : Pulse.Family} {n : ℕ}
variable {A : Waves} {t : ℝ} {j : ℕ}

namespace Outline
variable (h : Outline γ F C N δ T z f g)
include h

theorem positive (i : y∈Icc 0 π) (m : 0<sin y)
    (a : Graph.Estimates (δ^12*F.A.shape y) C A) (x : ℝ) :
    δ^37 < reference F N δ z y A T x := by
  have k := h.limits
  have s := k.small
  have d := k.balance i m a (N*y-(x-N*cos y)/sin y)
  have l : 0≤Lift.initial N y := Lift.nonneg (Lift.size_pos k.large).le _ _
  rw [reference,freeze,offset]
  linarith only [h.rise,d,mul_nonneg k.large.le l,pow_pos s 37]

end Outline

namespace Outline
variable (h : Outline γ F C n δ T z f g)
include h

theorem resolved (s : Supply C δ) : Ready γ T δ := by
  apply h.ready
  apply h.models
  intro y i j
  obtain ⟨A,a⟩ := s _ (F.A.bounded i)
  have p := (Lift.width_pos h.limits.large).trans_le j
  exact ⟨reference F n δ z y A,reference_trial p a _ _,h.limits.shallow i p a _,
    h.positive i p a,reference_start F _ _ _ _ A,reference_slope p a _ _⟩

theorem separation (s : Supply C δ) {Z : ℝ → ℝ → ℂ}
    (d : Collar.Forward γ Z) : ∀ q, 0<(Z T q).im :=
  (h.resolved s).positive d

end Outline

end

/-! ## Analytic switches for every localized pulse and every small exponent -/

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

/-- Uniform over all matched histories and all ordinary continuations,
at the prescribed time in the units of the enlarged initial curve. -/
theorem ordinary_at_horizon (F : Pulse.Family) (a : 0<κ) (b : κ≤1/10000) :
    ∀ᶠ n : ℕ in atTop, 0<horizon n κ ∧
      ∀ S H G Z, Start F κ n S H G Z → ∀ q, 0<(Z (horizon n κ) q).im := by
  obtain ⟨C,i,u⟩ := supply F
  have t : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [t.eventually (budget_eventually i a b),t.eventually (u κ a)] with n k s
  exact ⟨k.geom.duration,fun _ _ _ _ h => (outline h k).separation s h.motion⟩

theorem at_frequency (F : Pulse.Family) (a : 0<κ) (b : κ≤1/10000) :
    ∀ᶠ n in atTop, AtFrequency F κ n := by
  filter_upwards [ordinary_at_horizon F a b] with n i
  exact fun _ _ _ _ h => ⟨horizon n κ,i.1,i.2 _ _ _ _ h⟩

/-- The positive-time arc and the embedded shrinking history use the same initial data. -/
theorem switches (F : Pulse.Family) (a : 0<κ) (b : κ≤1/10000) :
    ∀ᶠ n : ℕ in atTop, Even n →
      ∃ Y W, Switch Complex.I 0 Y W (horizon n κ/(n:ℝ)^4) := by
  filter_upwards [matched F a b,ordinary_at_horizon F a b] with n d u i
  obtain ⟨S,H,G,Z,h,r⟩ := d i
  exact r _ u.1 (u.2 _ _ _ _ h)

/-- No amplitude family, PDE input or switch is assumed. -/
theorem exists_switch : ∃ Y W T, Switch Complex.I 0 Y W T := by
  obtain ⟨A⟩ := Pulse.Envelope.exists_envelope
  obtain ⟨F,_⟩ := Pulse.build A
  obtain ⟨n,e,h⟩ := (Nat.frequently_even.and_eventually
    (switches F (by norm_num : (0:ℝ)<1/10000) le_rfl)).exists
  obtain ⟨Y,W,g⟩ := h e
  exact ⟨Y,W,_,g⟩

/-- An initially embedded closed curve of any given length moves, in finite
time, across a horizontal line with an arbitrarily large vertical gap. -/
theorem embedded_gap {L : ℝ} (l : 0<L) (R : ℝ) :
    ∃ T γ, Gap.Evolution Gap.freeSpeed T γ ∧ Gap.Embedded (γ 0) ∧
      Repeat.length (γ 0) = L ∧ R < Gap.gap (-Complex.I) (γ 0) (γ T) ∧
      ∀ x, 0 < (γ 0 x).im ∧ (γ T x).im < 0 := by
  obtain ⟨_,_,_,s⟩ := exists_switch
  exact s.unbounded l R

end

end WeightedOval

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.WeightedOval.supply
#print axioms MigrationGeometry.Carrier.WeightedOval.spatial_estimate
#print axioms MigrationGeometry.Carrier.WeightedOval.scaled_estimate
#print axioms MigrationGeometry.Carrier.WeightedOval.power_cost
#print axioms MigrationGeometry.Carrier.WeightedOval.reference_trial
#print axioms MigrationGeometry.Carrier.WeightedOval.reference_start
#print axioms MigrationGeometry.Carrier.WeightedOval.reference_slope
#print axioms MigrationGeometry.Carrier.WeightedOval.Budget.shallow
#print axioms MigrationGeometry.Carrier.WeightedOval.Budget.gain_lower
#print axioms MigrationGeometry.Carrier.WeightedOval.Budget.loss
#print axioms MigrationGeometry.Carrier.WeightedOval.Budget.balance
#print axioms MigrationGeometry.Carrier.WeightedOval.Outline.positive
#print axioms MigrationGeometry.Carrier.WeightedOval.Outline.resolved
#print axioms MigrationGeometry.Carrier.WeightedOval.Outline.separation
#print axioms MigrationGeometry.Carrier.WeightedOval.ordinary_at_horizon
#print axioms MigrationGeometry.Carrier.WeightedOval.at_frequency
#print axioms MigrationGeometry.Carrier.WeightedOval.switches
#print axioms MigrationGeometry.Carrier.WeightedOval.exists_switch
#print axioms MigrationGeometry.Carrier.WeightedOval.embedded_gap

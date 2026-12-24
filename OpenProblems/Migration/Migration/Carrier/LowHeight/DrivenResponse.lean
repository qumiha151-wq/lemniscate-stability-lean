import Migration.Carrier.LowHeight.LowCoordinates

/-! # Solve the low height equation by freezing only its spatial pole -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace LowHeight

section
open MigrationGeometry.Density TimeFourier TimeSynthesis MovingDensity SpectralData
variable {N A B K t q ξ η δ l : ℝ} {k J ℓ : ℕ} {σ a w : ℂ}
variable {c : ℕ → ℝ} {d X : ℝ → ℝ}
variable {U V : ℝ → ℝ → ℂ} {D : ℝ → Split}
variable {f g y z : ℝ → ℂ}
variable {ζ C H S : ℝ} {T : ℝ → ℝ → ℂ} {G : ℝ → ℝ → ℝ → ℂ}
variable {Y : ℝ → ℝ}
variable {P Q Z : Source → ℝ → ℝ → ℂ} {M : ℝ → ℝ → ℂ} {τ : ℂ}
variable {u v : Source} {i : Port}
variable (b : Setting k J N B c d l)
variable {j : SpectralData.Part}

def level (e : Bool) : ℕ := if e then 1 else 0

def gPort (e : Bool) : Port := if e then .g₁ else .g₀

def couple (k : ℕ) (N : ℝ) (d : ℝ → ℝ) (l : ℝ) (e : Bool) (u : Source) (η q : ℝ) :=
  feed k N (gPort e) u η q+2*modulate d l share (piece k N d l (.quotient e)) u η q

def coupleCost (J k : ℕ) (B : ℝ) (c : ℕ → ℝ) (N : ℝ) :=
  3+2*(transfer J k N B c 1 17*groundCost J k B c N)

theorem coupleCost_log (p : 0≤B) (J k : ℕ) (c : ℕ → ℝ) :
    LogBound (coupleCost J k B c) :=
  (LogBound.const (by norm_num : (0:ℝ)≤3)).add
    ((LogBound.const (by norm_num : (0:ℝ)≤2)).mul
    ((transfer_log (LogBound.const zero_le_one) (LogBound.const (by norm_num : (0:ℝ)≤17))
      p J k c).mul (groundCost_log p J k c)))

include b in
theorem coupling (e : Bool) :
    Channel 1 (slow (level e) k N) (coupleCost J k B c N) (couple k N d l e) ∧
      ∀ u t q, invert (couple k N d l e u) t q =
        physical (lowerBand k N) u (gPort e) t q+
        2*share q (d t)*invert (piece k N d l (.quotient e) u) t q := by
  have j : level e ≤ 2 := by cases e <;> decide
  have f : Channel 1 (slow (level e) k N) 3 (feed k N (gPort e)) := by
    cases e
    · exact feed_bound b.one k .g₀
    exact feed_bound b.one k .g₁
  have a : Channel 1 (slow (level e) k N) (groundCost J k B c N)
      (piece k N d l (.quotient e)) :=
    piece_bound b (j:=.quotient e) (by cases e; rfl; exact adjust_one k N) j
  obtain ⟨m,y⟩ := multiply b j a (share_bound b.pos) share_even
  refine ⟨?_,fun u t q => ?_⟩
  · have r := f.add (m.scale 2)
    rw [Complex.norm_ofNat] at r
    exact r
  unfold couple
  rw [invert_add f (m.scale 2) (b.integral j) (b.integral j),invert_scale,y,
    mul_assoc]
  rfl

theorem radius (p : 0<δ) (q : ℝ) : 0<R δ q :=
  add_pos_of_nonneg_of_pos (abs_nonneg _) p

include b in
theorem height_forcing (u : Source) (t q : ℝ) :
    (R (d t) q:ℂ)⁻¹*invert (couple k N d l false u) t q+invert (couple k N d l true u) t q =
      force (lowerBand k N) d u .G t q+2*(d t:ℂ)*(ground k N d u t).val .r q := by
  have h := (ground_data b u t q).2.2.2.2
  have m : (R (d t) q:ℂ) ≠ 0 := by exact_mod_cast (radius (b.actual t) q).ne'
  rw [(coupling b false).2,(coupling b true).2]
  simp only [share,force,assemble,gPort,Bool.false_eq_true,↓reduceIte]
  field_simp
  linear_combination 2*(d t:ℂ)*h

end

/-! ## A fixed pole and a regular part define a controlled periodic forcing -/

section
open MigrationGeometry.Density TimeFourier TimeSynthesis MovingDensity SpectralData
variable {N A B K t q ξ η δ l : ℝ} {k J ℓ : ℕ} {σ a w : ℂ}
variable {c : ℕ → ℝ} {d X : ℝ → ℝ}
variable {U V : ℝ → ℝ → ℂ} {D : ℝ → Split}
variable {f g y z : ℝ → ℂ}
variable {ζ C H S : ℝ} {T : ℝ → ℝ → ℂ} {G : ℝ → ℝ → ℝ → ℂ}
variable {Y : ℝ → ℝ}
variable {P Q Z : Source → ℝ → ℝ → ℂ} {M : ℝ → ℝ → ℂ} {τ : ℂ}
variable {u v : Source} {i : Port}
variable (b : Setting k J N B c d l)
variable {j : SpectralData.Part}

def pair (δ : ℝ) (P Q : Source → ℝ → ℝ → ℂ) (u : Source) (η q : ℝ) :=
  (R δ q:ℂ)⁻¹*P u η q+Q u η q

theorem pair_map (h : Maps P) (g : Maps Q) (δ : ℝ) : Maps (pair δ P Q) := by
  intro a u v η q
  simp only [pair,h a u v η q,g a u v η q]
  ring

theorem pair_peak (n : 1≤N) (p : 0<δ) (h : Channel 1 (slow 0 k N) A P)
    (g : Channel 1 (slow 1 k N) K Q) (u : Source) :
    Peak δ (slow 0 k N) ((A+K)*‖u‖) (pair δ P Q u) := by
  have i := h.profile u
  have j := g.profile u
  have z (q : ℝ) : (R δ q:ℂ)≠0 := by exact_mod_cast (radius p q).ne'
  refine ⟨⟨?_,?_⟩,mul_nonneg (add_nonneg h.size g.size) (norm_nonneg _),?_⟩
  · exact ((show Continuous (fun x : ℝ×ℝ => (R δ x.2:ℂ)) from by unfold R; fun_prop).inv₀
      (fun x => z x.2) |>.mul i.joint).add j.joint
  · intro η
    constructor <;> intro q <;>
      simp only [pair,R,sin_add_two_pi,sin_pi_sub,(i.parity η).per q,(j.parity η).per q,
        (i.parity η).flip q,(j.parity η).flip q,one_mul]
  intro η q
  have y := (radius p q)
  have a := (h.mono (slow_env n 0 k) (le_add_of_nonneg_right g.size)).profile u
  have b := (g.mono (slow_env n 1 k) (le_add_of_nonneg_left h.size)).profile u
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos y]
  apply (add_le_add (mul_le_mul_of_nonneg_left (a.bound η q) (inv_nonneg.mpr y.le))
    (b.bound η q)).trans_eq
  rw [slow_succ]
  ring

theorem pair_value (h : Channel 1 X A P) (g : Channel 1 Y K Q)
    (e : Integrable X) (f : Integrable Y) (δ : ℝ) (u : Source) (t q : ℝ) :
    invert (pair δ P Q u) t q = (R δ q:ℂ)⁻¹*invert (P u) t q+invert (Q u) t q := by
  unfold invert pair
  rw [inverse_add (((h.trace e u).int q).const_mul _) ((g.trace f u).int q),inverse_scale]

theorem Setting.base (b : Setting k J N B c d l) : Params (lower N) (frequency 0) :=
  b.thin.params ⟨le_rfl,(show lower N≤d 0 from (b.time.range 0).1).trans (b.time.range 0).2⟩

end

/-! ## Freeze only the pole of the low height equation -/

section
open MigrationGeometry.Density TimeFourier TimeSynthesis MovingDensity SpectralData
variable {N A B K t q ξ η δ l : ℝ} {k J ℓ : ℕ} {σ a w : ℂ}
variable {c : ℕ → ℝ} {d X : ℝ → ℝ}
variable {U V : ℝ → ℝ → ℂ} {D : ℝ → Split}
variable {f g y z : ℝ → ℂ}
variable {ζ C H S : ℝ} {T : ℝ → ℝ → ℂ} {G : ℝ → ℝ → ℝ → ℂ}
variable {Y : ℝ → ℝ}
variable {P Q Z : Source → ℝ → ℝ → ℂ} {M : ℝ → ℝ → ℂ} {τ : ℂ}
variable {u v : Source} {i : Port}
variable (b : Setting k J N B c d l)
variable {j : SpectralData.Part}

def driven (k : ℕ) (N : ℝ) (d : ℝ → ℝ) (l : ℝ) :=
  pair (lower N) (modulate d l (ratio (lower N)) (couple k N d l false))
    (couple k N d l true)

def drivenCost (J k : ℕ) (B : ℝ) (c : ℕ → ℝ) (N : ℝ) :=
  transfer J k N B c 1 16*coupleCost J k B c N+coupleCost J k B c N

theorem drivenCost_log (p : 0≤B) (J k : ℕ) (c : ℕ → ℝ) :
    LogBound (drivenCost J k B c) := by
  have h := coupleCost_log p J k c
  exact ((transfer_log (LogBound.const zero_le_one) (LogBound.const (by norm_num : (0:ℝ)≤16))
    p J k c).mul h).add h

include b in
theorem driven_data :
    Maps (driven k N d l) ∧
    (∀ u, Peak (lower N) (slow 0 k N) (drivenCost J k B c N*‖u‖) (driven k N d l u)) ∧
    ∀ u t q, invert (driven k N d l u) t q =
      (R (d t) q:ℂ)⁻¹*invert (couple k N d l false u) t q+invert (couple k N d l true u) t q := by
  obtain ⟨i,w⟩ := multiply b (ℓ:=0) (by decide) (coupling b false).1
    (lower_ratio b.pos) (ratio_even _)
  have j : Channel 1 (slow 1 k N) (coupleCost J k B c N) (couple k N d l true) :=
    (coupling b true).1
  refine ⟨pair_map i.map j.map _,pair_peak b.one b.base.pos i j,fun u t q => ?_⟩
  unfold driven
  rw [pair_value i j (b.integral (by decide)) (b.integral (by decide)),w,ratio]
  have h : (R (lower N) q:ℂ) ≠ 0 := by exact_mod_cast (radius b.base.pos q).ne'
  rw [←mul_assoc,←mul_div_assoc,inv_mul_cancel₀ h,one_div]

end

/-! ## The complete low-frequency height and slope as linear families -/

section
open MigrationGeometry.Density TimeFourier TimeSynthesis MovingDensity SpectralData
variable {N A B K t q ξ η δ l : ℝ} {k J ℓ : ℕ} {σ a w : ℂ}
variable {c : ℕ → ℝ} {d X : ℝ → ℝ}
variable {U V : ℝ → ℝ → ℂ} {D : ℝ → Split}
variable {f g y z : ℝ → ℂ}
variable {ζ C H S : ℝ} {T : ℝ → ℝ → ℂ} {G : ℝ → ℝ → ℝ → ℂ}
variable {Y : ℝ → ℝ}
variable {P Q Z : Source → ℝ → ℝ → ℂ} {M : ℝ → ℝ → ℂ} {τ : ℂ}
variable {u v : Source} {i : Port}
variable (b : Setting k J N B c d l)
variable {j : SpectralData.Part}

def heightSpec (k : ℕ) (N : ℝ) (d : ℝ → ℝ) (l : ℝ) (u : Source) :=
  ordinate (driven k N d l u)

def slopeSpec (k : ℕ) (N : ℝ) (d : ℝ → ℝ) (l : ℝ) (u : Source) :=
  slope (driven k N d l u)

def responseCost (J k : ℕ) (B : ℝ) (c : ℕ → ℝ) (N : ℝ) :=
  560*Peaks.cost (lower N)*drivenCost J k B c N

theorem cost_lower (n : 1≤N) : 0≤Peaks.cost (lower N) := by
  have p : 0<lower N := Real.rpow_pos_of_pos (zero_lt_one.trans_le n) _
  have h : lower N≤1 := Real.rpow_le_one_of_one_le_of_nonpos n (by norm_num)
  exact add_nonneg zero_le_one (log_nonneg ((one_le_div p).mpr (by linarith)))

theorem responseCost_log (p : 0≤B) (J k : ℕ) (c : ℕ → ℝ) :
    LogBound (responseCost J k B c) := by
  have h : LogBound (fun N => Peaks.cost (lower N)) := by
    refine ⟨3+101/100,by norm_num,1,?_⟩
    filter_upwards [eventually_ge_atTop (1:ℝ)] with N n
    exact ⟨cost_lower n,cost_power (by norm_num : (0:ℝ)<101/100) n⟩
  exact ((LogBound.const (by norm_num : (0:ℝ)≤560)).mul h).mul (drivenCost_log p J k c)

include b in
theorem response :
    Channel 1 (fun η => slow 0 k N η/μ η) (responseCost J k B c N) (heightSpec k N d l) ∧
    Channel (-1) (slow 0 k N) (responseCost J k B c N) (slopeSpec k N d l) := by
  obtain ⟨m,h,_⟩ := driven_data b
  have a (u : Source) := (h u).profile b.base.pos b.base.small
    (fun η => (slow_pos b.one _ _ η).le)
  have r (z : ℂ) (u v : Source) (η : ℝ) := (h u).toInput.map (h v).toInput z η
  have e (z : ℂ) (u v : Source) := funext fun η => funext (m z u v η)
  have g := (coupling b true).1.size
  have i := b.cost_pos (A:=1) (S:=16) zero_le_one (by norm_num)
  have s : 0≤responseCost J k B c N :=
    mul_nonneg (mul_nonneg (by norm_num) (cost_lower b.one)) (add_nonneg (mul_nonneg i g) g)
  refine ⟨⟨s,fun u => ?_,?_⟩,s,fun u => ?_,?_⟩
  · rw [responseCost,mul_assoc (560*_)]
    exact (a u).1
  · intro z u v η q
    unfold heightSpec
    rw [e z u v,(r z u v η).1]
  · rw [responseCost,mul_assoc (560*_)]
    exact (a u).2
  intro z u v η q
  unfold slopeSpec
  rw [e z u v,(r z u v η).2]

end

end LowHeight

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.LowHeight.coupleCost_log
#print axioms MigrationGeometry.Carrier.LowHeight.coupling
#print axioms MigrationGeometry.Carrier.LowHeight.height_forcing
#print axioms MigrationGeometry.Carrier.LowHeight.pair_map
#print axioms MigrationGeometry.Carrier.LowHeight.pair_peak
#print axioms MigrationGeometry.Carrier.LowHeight.pair_value
#print axioms MigrationGeometry.Carrier.LowHeight.Setting.base
#print axioms MigrationGeometry.Carrier.LowHeight.drivenCost_log
#print axioms MigrationGeometry.Carrier.LowHeight.driven_data
#print axioms MigrationGeometry.Carrier.LowHeight.responseCost_log
#print axioms MigrationGeometry.Carrier.LowHeight.response

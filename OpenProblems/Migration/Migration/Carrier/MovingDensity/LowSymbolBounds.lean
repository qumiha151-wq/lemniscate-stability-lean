import Migration.Carrier.MovingDensity.ReducedPair
import Migration.Carrier.MovingDensity.LowBand

/-! # Uniform control of every logarithmic derivative in the reduced low band -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace MovingDensity

section
open MigrationGeometry.Density
variable {u v : Phase} {μ N d x q K L : ℝ}
variable {w : ℂ} {s : State} {f : Data}
variable {c : Chart}
variable {g : Data} {n : ℕ}
variable {A B k : ℝ} {i j : ℕ} {y : ℝ → State} {z : ℝ → Data}
variable {a b : ℝ} {g₁ g₂ : ℝ → ℂ}
variable {D : Split}
variable {e : ℝ}

namespace Symbol

theorem yz (a : Symbol d μ y N B) (p : 0<d) (m : 1≤μ) (x : ℝ) :
    Control (fun t => (y t).val .y x) N B ∧ Control (fun t => (y t).val .z x) N B := by
  have h := zero_lt_one.trans_le m
  have g := a.readout p h .y x (by decide) (by decide)
  have j := a.readout p h .z x (by decide) (by decide)
  rw [amplitude] at g
  rw [amplitude,mul_one] at j
  exact ⟨g.mono (mul_le_of_le_one_right a.pos ((div_le_one h).mpr m)) le_rfl,j⟩

theorem tilted (a : Symbol d μ y N B) (p : 0<d) (m : 1≤μ) :
    Control (fun t => tilt (path d t) (y t)) (2*N) (B+1) := by
  have h := zero_lt_one.trans_le m
  have z := (a.yz p m 0).2.widen zero_le_one
  have v := (path_control p).mul (a.turn p h)
  rw [add_comm (1:ℝ)] at v
  apply (z.add v).mono _ le_rfl
  have f : 0<1/μ+d := by positivity
  rw [←mul_div_assoc]
  have e := (div_le_iff₀ f).mpr (show d*N≤N*(1/μ+d) by
    linarith [mul_nonneg a.pos (show 0≤1/μ by positivity)])
  linarith

theorem mass_error (a : Symbol d μ y N B) (p : 0<d) (m : 1≤μ) (x : ℝ) :
    Control (fun t => massError (path d t) (y t) x) (4*d*N) (B+2) := by
  obtain ⟨f,g⟩ := a.yz p m x
  have k := ((g.small (cos_norm x)).add (f.small (sin_norm x))).widen zero_le_one
  apply ((path_control p).mul (((a.tilted p m).small (wave_norm x)).sub k)).mono
    (le_of_eq (by ring)) (by linarith)

theorem flux_error (a : Symbol d μ y N B) (p : 0<d) (m : 1≤μ)
    (l : ‖w‖≤μ^2) (x : ℝ) :
    Control (fun t => fluxError (path d t) w (y t) x) (3*μ^2*d*N) (B+2) := by
  have g := ((a.yz p m x).1.small (cos_norm x)).widen zero_le_one
  have c : ‖si x*co x‖≤1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (sin_norm x)).trans (cos_norm x)
  have u := ((path_control p).mul (g.add ((a.tilted p m).small c))).scale w
  apply u.mono _ (by linarith)
  have := a.pos
  linarith [mul_le_mul_of_nonneg_right l (by positivity : 0≤d*N)]

end Symbol

end

/-! ## Explicit all-order bounds for the two errors in the reduced pair -/

section
open MigrationGeometry.Density
variable {u v : Phase} {μ N d x q K L : ℝ}
variable {w : ℂ} {s : State} {f : Data}
variable {c : Chart}
variable {g : Data} {n : ℕ}
variable {A B k : ℝ} {i j : ℕ} {y : ℝ → State} {z : ℝ → Data}
variable {a b : ℝ} {g₁ g₂ : ℝ → ℂ}
variable {D : Split}
variable {e : ℝ}

theorem freq_one (m : 0<μ) (l : μ^2=1+|w.im|) : 1≤μ := by
  nlinarith [abs_nonneg w.im]

def lowState (d : ℝ) (w : ℂ) (D : Split) := frozen d w D.low

theorem Split.Five.low_symbol (h : D.Five μ N) (a : Params d w)
    (m : 0<μ) (l : μ^2=1+|w.im|) :
    Symbol d μ (lowState d w D) (loss d*N) (inverseRate d) :=
  (h.low_cost a.pos m).frozen a m l

theorem Split.Five.low_errors (h : D.Five μ N) (a : Params d w)
    (m : 0<μ) (l : μ^2=1+|w.im|) (x : ℝ) :
    Control (fun t => excessMass (path d t) (lowState d w D t) D x)
      (5*d*(loss d*N)) (inverseRate d+2) ∧
    Control (fun t => fluxRemainder (path d t) w (lowState d w D t) D x)
      (4*μ^2*d*(loss d*N)) (inverseRate d+2) := by
  have y := h.low_symbol a m l
  have v := freq_one m l
  have r := y.mass_error a.pos v x
  have u := y.flux_error a.pos v (Root.norm a.shift l) x
  have s : 1+0 ≤ inverseRate d+2 := by linarith [y.rate]
  have k (i : Row) := ((path_control a.pos).mul
    (Control.const (D.ramp.val i x) (le_refl 0))).mono le_rfl s
  have b := le_mul_of_one_le_left h.pos a.loss_ge
  constructor
  · apply (r.add (k .P)).mono _ le_rfl
    linarith [mul_le_mul_of_nonneg_left ((h.P₁ x).trans b) a.pos.le]
  · apply (u.sub (k .J)).mono _ le_rfl
    have t := (h.J₁ x).trans (mul_le_mul b (by nlinarith : μ≤μ^2) m.le y.pos)
    linarith [mul_le_mul_of_nonneg_left t a.pos.le]

end

/-! ## Uniformity through an arbitrarily thin lower end for each fixed derivative order -/

section
open MigrationGeometry.Density
variable {u v : Phase} {μ N d x q K L : ℝ}
variable {w : ℂ} {s : State} {f : Data}
variable {c : Chart}
variable {g : Data} {n : ℕ}
variable {A B k : ℝ} {i j : ℕ} {y : ℝ → State} {z : ℝ → Data}
variable {a b : ℝ} {g₁ g₂ : ℝ → ℂ}
variable {D : Split}
variable {e : ℝ}

theorem power_uniform (p : 0<d) (h : d≤e) (r : e≤1/2)
    (t : (n:ℝ)≤Peaks.cost e) :
    d*loss d^n ≤ e*loss e^n := by
  have u := p.trans_le h
  have b := zero_lt_one.trans_le (Peaks.cost_ge u r)
  have v := log_nonneg (show 1≤e/d by rw [le_div_iff₀ p,one_mul]; exact h)
  have s : Peaks.cost d = Peaks.cost e + Real.log (e/d) := by
    unfold Peaks.cost
    rw [log_div (by norm_num) p.ne',log_div (by norm_num) u.ne',log_div u.ne' p.ne']
    ring
  have m : 0<loss e := mul_pos (by have := Phase.height_large; positivity) b
  let x := Real.log (e/d)/Peaks.cost e
  have k : 0≤x := div_nonneg v b.le
  have g : loss d = (x+1)*loss e := by
    unfold loss x
    rw [s]
    field_simp
    ring
  have w : (x+1)^n ≤ e/d := by
    apply le_trans (pow_le_pow_left₀ (by positivity) (add_one_le_exp x) _)
    rw [←exp_nat_mul,←exp_log (div_pos u p),exp_le_exp]
    exact (mul_le_mul_of_nonneg_right t k).trans_eq (mul_div_cancel₀ _ b.ne')
  rw [g,mul_pow,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (mul_le_mul_of_nonneg_left w p.le).trans_eq (mul_div_cancel₀ _ p.ne')

def lowPrice (e : ℝ) (n : ℕ) := (n.factorial:ℝ)*18^n*(e*loss e^(n+1))

theorem uniform_error {C : ℝ} (a : Params d w) (h : d≤e) (r : e≤1/2)
    (t : ((n+1:ℕ):ℝ)≤Peaks.cost e) (p : 0≤N) (c : 0≤C)
    (v : Control g₁ (C*d*(loss d*N)) (inverseRate d+2)) :
    ‖iteratedDeriv n g₁ 0‖ ≤ C*lowPrice e n*N := by
  have i := a.loss_ge
  have y : 0≤loss d := by linarith
  have b := a.pos
  have l := v.mono le_rfl (show inverseRate d+2≤18*loss d by unfold inverseRate; linarith)
  apply (l.bound n).trans
  unfold major lowPrice
  rw [mul_pow]
  have j := mul_le_mul_of_nonneg_left (power_uniform a.pos h r t)
    (show 0≤C*n.factorial*18^n*N by positivity)
  rw [pow_succ (loss d)] at j
  linarith only [j]

theorem Split.Five.uniform_errors (h : D.Five μ N) (a : Params d w)
    (m : 0<μ) (l : μ^2=1+|w.im|) (x : ℝ) (b : d≤e) (r : e≤1/2)
    (t : ((n+1:ℕ):ℝ)≤Peaks.cost e) :
    ‖iteratedDeriv n (fun t => excessMass (path d t) (lowState d w D t) D x) 0‖ ≤
        5*lowPrice e n*N ∧
    ‖iteratedDeriv n (fun t => fluxRemainder (path d t) w (lowState d w D t) D x) 0‖ ≤
        4*μ^2*lowPrice e n*N := by
  obtain ⟨f,g⟩ := h.low_errors a m l x
  exact ⟨uniform_error a b r t h.pos (by norm_num) f,
    uniform_error a b r t h.pos (by positivity) g⟩

end

/-! ## All fixed log derivatives of both defects are small on the whole low band -/

section
open MigrationGeometry.Density
variable {u v : Phase} {μ N d x q K L : ℝ}
variable {w : ℂ} {s : State} {f : Data}
variable {c : Chart}
variable {g : Data} {n : ℕ}
variable {A B k : ℝ} {i j : ℕ} {y : ℝ → State} {z : ℝ → Data}
variable {a b : ℝ} {g₁ g₂ : ℝ → ℂ}
variable {D : Split}
variable {e : ℝ}

theorem price_decay {α β C : ℝ} (a : 0<α) (b : β<α) (c : 0<C) (j n : ℕ) :
    ∀ᶠ N : ℝ in atTop,
      N^(-α) ≤ 1/2 ∧ ((n+1:ℕ):ℝ) ≤ Peaks.cost (N^(-α)) ∧
      C*Correction.loss j N * lowPrice (N^(-α)) n ≤ N^(-β) := by
  let Y := 213820*Phase.heightC
  have y : 0<Y := by unfold Y; have := Phase.height_large; positivity
  let Z := C*n.factorial*18^n*(Y*(3+α))^(n+1)
  have z : 0<Z := by unfold Z; positivity
  have t := tendsto_rpow_neg_atTop a
  filter_upwards [Correction.absorb_gap (neg_lt_neg b) (inv_pos.mpr z) (j+(n+1)),
    eventually_ge_atTop 1,t.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/2)),
    tendsto_log_atTop.eventually (eventually_ge_atTop ((n:ℝ)/α))] with N h e u r
  have d := zero_lt_one.trans_le e
  have p := rpow_pos_of_pos d (-α)
  have i := (div_le_iff₀ a).mp r
  refine ⟨u,?_,?_⟩
  · rw [Peaks.cost,log_div (by norm_num) p.ne',log_rpow d]
    push_cast
    linarith [log_nonneg (by norm_num : (1:ℝ)≤3)]
  have g := (le_inv_mul_iff₀ z).mp h
  have k : loss (N^(-α)) ≤ Y*(3+α)*Correction.loss 1 N := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (cost_power a e) y.le
  have v := pow_le_pow_left₀ (mul_nonneg y.le (zero_le_one.trans (Peaks.cost_ge p u))) k (n+1)
  have f := Correction.loss_pos e j
  apply le_trans _ g
  unfold lowPrice Z
  have r₁ := mul_le_mul_of_nonneg_left v
    (show 0≤C*Correction.loss j N*n.factorial*18^n*N^(-α) by positivity)
  rw [mul_pow (Y*(3+α)),Correction.loss,Correction.loss,pow_one] at r₁
  rw [Correction.loss,Correction.loss,pow_add (1+Real.log N)]
  unfold Y at r₁
  unfold loss
  linarith only [r₁]

theorem low_band_errors {C : ℝ} (b : 0≤B) (c : 0<C) (j n : ℕ) :
    ∀ᶠ M : ℝ in atTop, ∀ {d μ N : ℝ} {w : ℂ} {D : Split},
    D.Five μ N → Params d w → 0<μ → μ^2=1+|w.im| →
    d≤M^(-(77/100:ℝ)) → |w.im|≤B*M^(74/100:ℝ) → ∀ x,
    C*Correction.loss j M *
      ‖iteratedDeriv n (fun t => excessMass (path d t) (lowState d w D t) D x) 0‖ ≤
        M^(-(76/100:ℝ))*N ∧
    C*Correction.loss j M *
      ‖iteratedDeriv n (fun t => fluxRemainder (path d t) w (lowState d w D t) D x) 0‖ ≤
        M^(-(2/100:ℝ))*N := by
  have v0 := price_decay (by norm_num : (0:ℝ)<77/100) (by norm_num : (76:ℝ)/100<77/100)
    (by positivity : 0<C*(5+4*B)) j n
  filter_upwards [v0,eventually_ge_atTop 1] with M v t
  intro d μ N w D h a m l u i x
  obtain ⟨r,q,z⟩ := v
  obtain ⟨f,g⟩ := h.uniform_errors a m l x u r q
  have p := zero_lt_one.trans_le t
  have e := Correction.loss_pos t j
  have y : 0≤lowPrice (M^(-(77/100:ℝ))) n*N := by linarith only [(norm_nonneg _).trans f]
  have k := mul_le_mul_of_nonneg_right z h.pos
  have L := mul_pos c e
  constructor
  · apply (mul_le_mul_of_nonneg_left f L.le).trans
    linarith only [k,mul_nonneg (mul_nonneg L.le b) y]
  · have j₀ : 4*μ^2 ≤ (5+4*B)*M^(74/100:ℝ) := by
      linarith [one_le_rpow t (by norm_num : (0:ℝ)≤74/100)]
    have j₁ := mul_le_mul_of_nonneg_right j₀ y
    apply (mul_le_mul_of_nonneg_left g L.le).trans
    have k₁ := mul_le_mul_of_nonneg_right k (rpow_pos_of_pos p (74/100:ℝ)).le
    rw [show M^(-(2/100:ℝ))=M^(-(76/100:ℝ))*M^(74/100:ℝ) by rw [←rpow_add p]; norm_num]
    linarith only [mul_le_mul_of_nonneg_left j₁ L.le,k₁]

end

end MovingDensity

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.MovingDensity.Symbol.mass_error
#print axioms MigrationGeometry.Carrier.MovingDensity.Symbol.flux_error
#print axioms MigrationGeometry.Carrier.MovingDensity.Split.Five.low_errors
#print axioms MigrationGeometry.Carrier.MovingDensity.power_uniform
#print axioms MigrationGeometry.Carrier.MovingDensity.Split.Five.uniform_errors
#print axioms MigrationGeometry.Carrier.MovingDensity.price_decay
#print axioms MigrationGeometry.Carrier.MovingDensity.low_band_errors

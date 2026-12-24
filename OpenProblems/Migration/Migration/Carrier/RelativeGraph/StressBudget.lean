import Migration.Carrier.RelativeGraph.LocalExpense

/-! # A uniform time integral from the initial bending and local length -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace RelativeGraph

section
open Stress
variable {M : Stress.Motion} {S t s q x y a b m : ℝ} {V : ℝ → ℝ → ℝ}
variable {w : ℝ → Window} {δ u v l : ℝ}
variable {p : Jet} {U : Window} {L : ℝ}
variable {A B C D H R F K r f g d j : ℝ}
variable {T : Track} {Z P : ℝ}

/-- Small weighted bending, controlled local length and enough time
to compare with a periodic graph. None of the conditions concern later
slices of the motion. -/
structure Budget (T : Track) (S δ : ℝ) : Prop where
  tiny : Tiny δ
  time : 2560000*δ*S ≤ 1
  balance : Balance T S (δ^4)
  bending : T.P 0 ≤ δ^18
  length : δ^5*T.J 0 ≤ 1

namespace Budget
variable (h : Budget T S δ)
include h

theorem initial : T.Y (δ^4) 0 ≤ 2*δ^3 := by
  have a := h.tiny.pos
  have b := pow_le_pow_of_le_one a.le h.tiny.unit (by decide : 3≤18)
  unfold Track.Y
  linear_combination h.bending + b + δ^3*h.length

theorem small (ht : t∈Icc 0 S) :
    2*(22008*(δ^4)^4+1500000*(δ^4)^3*T.Y (δ^4) 0)*t ≤ 1 := by
  have d := h.tiny.pos
  have k : δ≤1/4 := by linarith only [h.tiny.small]
  have q : δ^15 ≤ δ/4 := by
    apply (pow_le_pow_of_le_one d.le h.tiny.unit (by decide : 2≤15)).trans
    nlinarith only [mul_le_mul_of_nonneg_left k d.le]
  have z : 2*(22008*(δ^4)^4+1500000*(δ^4)^3*T.Y (δ^4) 0) ≤ 2560000*δ := by
    have w := pow_le_pow_of_le_one d.le h.tiny.unit (by decide : 15≤16)
    linarith only [q,w,mul_le_mul_of_nonneg_left h.initial (by positivity : 0≤δ^12),d]
  exact (mul_le_mul_of_nonneg_right z ht.1).trans
    ((mul_le_mul_of_nonneg_left ht.2 (by positivity)).trans h.time)

theorem small_bending (ht : t∈Icc 0 S) :
    2*(22000*(δ^4)^4+1500000*(δ^4)^3*T.P 0)*t ≤ 1 := by
  have a : T.P 0 ≤ T.Y (δ^4) 0 :=
    le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) h.balance.first.J_nn)
  apply le_trans _ (h.small ht)
  have p := ht.1
  have d := h.tiny.pos
  gcongr
  norm_num

end Budget

end

/-! ## Propagation to every time including the endpoints -/

section
open Stress
variable {M : Stress.Motion} {S t s q x y a b m : ℝ} {V : ℝ → ℝ → ℝ}
variable {w : ℝ → Window} {δ u v l : ℝ}
variable {p : Jet} {U : Window} {L : ℝ}
variable {A B C D H R F K r f g d j : ℝ}
variable {T : Track} {Z P : ℝ}
namespace Budget
variable (h : Budget T S δ)
include h

theorem P_bound (ht : t∈Icc 0 S) : T.P t≤2*δ^18 := by
  rcases ht.1.eq_or_lt with e|e
  · rw [←e]
    linarith only [h.bending,show 0≤δ^18 by positivity]
  have r := h.balance.restrict e ht.2
  exact (r.P_le_R ⟨e.le,le_rfl⟩).trans ((r.localization (h.small_bending ht)).trans
    (mul_le_mul_of_nonneg_left h.bending (by norm_num)))

theorem P_small (ht : t∈Icc 0 S) : T.P t<1/64 := by
  have d := h.tiny
  linarith only [h.P_bound ht,d.small,pow_le_of_le_one d.pos.le d.unit
    (by decide : 18≠0)]

theorem J_bound (ht : t∈Icc 0 S) : δ^5*T.J t≤4 := by
  rcases ht.1.eq_or_lt with e|e
  · rw [←e]
    linarith only [h.length]
  have r := (h.balance.restrict e ht.2).y_bound (h.small ht)
  have p : 0≤T.P t := (h.balance.slice t ht).P_nn
  have z := h.initial
  apply le_of_mul_le_mul_left _ (pow_pos h.tiny.pos 3)
  unfold Track.Y at r z
  linarith only [r,p,z]

theorem Z_bound : (∫ t in (0:ℝ)..S, T.Z t)≤8*δ^18 := by
  have e := h.balance.localization (h.small_bending ⟨h.balance.dur.le,le_rfl⟩)
  linarith only [e,show 0≤T.P S from h.balance.last.P_nn,h.bending]

theorem speed_bound (ht : t∈Icc 0 S) :
    (total (T.p t) (T.w t) (T.L t) (δ^3))^2 ≤ 4096*δ*T.Z t := by
  have p : 4*T.P t+2*(δ^3)^2*T.J t≤16*δ := by
    linarith only [h.P_bound ht,mul_le_mul_of_nonneg_left (h.J_bound ht) h.tiny.pos.le,
      pow_le_of_le_one h.tiny.pos.le h.tiny.unit (by decide : 18≠0)]
  refine (rate_integral (h.balance.slice t ht) (δ^3)).trans ?_
  change 256*T.Z t*(4*T.P t+2*(δ^3)^2*T.J t) ≤ _
  have z : 0≤T.Z t := (h.balance.slice t ht).Z_nn
  linear_combination 256*T.Z t*p

end Budget

end

/-! ## An explicit sixth-power curvature envelope -/

section
open Stress
variable {M : Stress.Motion} {S t s q x y a b m : ℝ} {V : ℝ → ℝ → ℝ}
variable {w : ℝ → Window} {δ u v l : ℝ}
variable {p : Jet} {U : Window} {L : ℝ}
variable {A B C D H R F K r f g d j : ℝ}
variable {T : Track} {Z P : ℝ}
namespace Tiny
variable (h : Tiny δ)
include h

theorem first_peak (p : P≤2*δ^18) (r : K^2≤6400*δ^4*P) : (128*K)^2≤δ^2 := by
  have d := h.pos
  have e := pow_le_one₀ d.le h.unit (n:=18)
  have j := pow_le_pow_left₀ (by positivity) h.small 2
  have a : 128^2*12800*δ^2≤1 := by linarith only [j,sq_nonneg δ]
  linarith only [r,mul_le_mul_of_nonneg_left (p.trans (by linarith only [e] : 2*δ^18≤2))
    (by positivity : 0≤δ^4),mul_le_mul_of_nonneg_right a (sq_nonneg δ)]

theorem second_peak (p : P≤2*δ^18) (r : K^6≤64*204800*P*Z) (z : 0≤Z) :
    (128*K)^6 ≤ δ^6*Z := by
  have d := h.pos
  have j := pow_le_pow_left₀ (by positivity) h.small 4
  have v : 128^6*64*204800*2*δ^12 ≤ 1 := by
    linarith only [j,pow_le_pow_of_le_one d.le h.unit (by decide : 4≤12),
      show 0≤δ^4 by positivity]
  linarith only [r,mul_le_mul_of_nonneg_right p z,
    mul_le_mul_of_nonneg_right v (by positivity : 0≤δ^6*Z)]

theorem peak (j : Valid p U L (δ^4)) (y : U.P p L≤2*δ^18)
    (k : 3/4<U.u s) :
    (128*|p.k s|)^6 ≤ δ^6*(1+U.Z p L) := by
  have t : (p.k s)^2 ≤ 4*(U.u s^2*p.k s^2) := by
    have r : 1≤4*U.u s^2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right r (sq_nonneg (p.k s))]
  have z := j.Z_nn
  rw [mul_pow,show |p.k s|^6=p.k s^6 by rw [show (6:ℕ)=2*3 by decide,pow_mul,sq_abs,pow_mul]]
  rcases j.weighted_peak s with a|a
  · have b := h.first_peak y (show (p.k s)^2≤6400*δ^4*U.P p L by linarith only [a,t])
    have f := pow_le_pow_left₀ (sq_nonneg _) b 3
    linarith only [f,show 0≤δ^6*U.Z p L by positivity]
  have b : (p.k s)^6 ≤ 64*204800*U.P p L*U.Z p L := by
    linarith only [pow_le_pow_left₀ (sq_nonneg _) t 3,a]
  linarith only [h.second_peak y b z,show 0≤δ^6 by positivity]

end Tiny

end

/-! ## A simultaneous scale for every active point -/

section
open Stress
variable {M : Stress.Motion} {S t s q x y a b m : ℝ} {V : ℝ → ℝ → ℝ}
variable {w : ℝ → Window} {δ u v l : ℝ}
variable {p : Jet} {U : Window} {L : ℝ}
variable {A B C D H R F K r f g d j : ℝ}
variable {T : Track} {Z P : ℝ}
namespace Budget
variable (h : Budget T S δ)
include h

theorem scale (ht : t∈Icc 0 S) :
    ∃ m, δ^3≤m ∧ (128*m)^6=δ^6*(1+T.Z t) ∧
      ∀ s, 3/4<(T.w t).u s → |(T.p t).k s|≤m := by
  have d := h.tiny.pos
  have a := h.balance.slice t ht
  have z : 0≤T.Z t := a.Z_nn
  let y := δ^6*(1+T.Z t)
  have o : 0≤y := by unfold y; positivity
  let m := y^((↑(6:ℕ):ℝ)⁻¹)/128
  have i : 0≤m := by unfold m; positivity
  have j : (128*m)^6=y := by
    unfold m
    rw [mul_div_cancel₀ _ (by norm_num : (128:ℝ)≠0)]
    exact Real.rpow_inv_natCast_pow o (by decide)
  have e {r : ℝ} (q : 0≤r) (k : (128*r)^6≤y) : r≤m := by
    rw [←j] at k
    exact le_of_mul_le_mul_left
      ((pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 6≠0)).mp k)
      (by norm_num : (0:ℝ)<128)
  refine ⟨m,e (by positivity) ?_,j,fun s k => e (abs_nonneg _) (h.tiny.peak a (h.P_bound ht) k)⟩
  have s : 128*δ^3≤δ := by
    have p : 128*δ≤1 := by linarith only [d,h.tiny.small]
    linarith only [mul_le_mul_of_nonneg_right p (sq_nonneg δ),pow_le_of_le_one d.le h.tiny.unit
      (by decide : 2≠0)]
  exact (pow_le_pow_left₀ (by positivity) s 6).trans
    (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right z))

end Budget

end

/-! ## The instantaneous coefficient is controlled by small time and integrated dissipation -/

section
open Stress
variable {M : Stress.Motion} {S t s q x y a b m : ℝ} {V : ℝ → ℝ → ℝ}
variable {w : ℝ → Window} {δ u v l : ℝ}
variable {p : Jet} {U : Window} {L : ℝ}
variable {A B C D H R F K r f g d j : ℝ}
variable {T : Track} {Z P : ℝ}
namespace Tiny
variable (h : Tiny δ)
include h

theorem lower_powers (z : 0≤Z) (m₀ : 0≤m) (p : m^6≤δ^6*(1+Z)) :
    m^2 ≤ δ+Z ∧ m^4 ≤ δ+Z := by
  have d := h.pos
  rcases le_total m δ with e|e
  · exact ⟨(pow_le_pow_left₀ m₀ e 2).trans ((pow_le_of_le_one d.le h.unit
      (by decide : 2≠0)).trans (le_add_of_nonneg_right z)),
      (pow_le_pow_left₀ m₀ e 4).trans ((pow_le_of_le_one d.le h.unit
      (by decide : 4≠0)).trans (le_add_of_nonneg_right z))⟩
  have j (n : ℕ) (b : n≤5) : m^6≤δ^n*(δ+Z) := by
    have r := pow_le_pow_of_le_one d.le h.unit (by omega : n+1≤6)
    have s := pow_le_pow_of_le_one d.le h.unit (by omega : n≤6)
    rw [pow_succ δ n] at r
    linarith only [p,r,mul_le_mul_of_nonneg_right s z]
  constructor
  · apply le_of_mul_le_mul_left _ (pow_pos d 4)
    linarith only [j 4 (by decide),mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ d.le e 4) (sq_nonneg m)]
  apply le_of_mul_le_mul_left _ (pow_pos d 2)
  linarith only [j 2 (by decide),mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ d.le e 2) (by positivity : 0≤m^4)]

theorem cost_bound (z : 0≤Z) (m₀ : 0≤m) (p : m^6≤δ^6*(1+Z)) (e : l^2≤4096*δ*Z) :
    cost m l ≤ 40000*(δ+Z) := by
  have d := h.pos
  obtain ⟨r,s⟩ := h.lower_powers z m₀ p
  have a : l^2≤Z := e.trans (mul_le_of_le_one_left z (by linarith only [h.small,d]))
  have b : l≤32*(δ+Z) := by
    nlinarith only [e,sq_nonneg (δ-Z),d,z]
  unfold cost
  linarith only [r,s,a,b,z,d]

end Tiny

end

/-! ## The total cost on the full time interval -/

section
open Stress
variable {M : Stress.Motion} {S t s q x y a b m : ℝ} {V : ℝ → ℝ → ℝ}
variable {w : ℝ → Window} {δ u v l : ℝ}
variable {p : Jet} {U : Window} {L : ℝ}
variable {A B C D H R F K r f g d j : ℝ}
variable {T : Track} {Z P : ℝ}

def price (T : Track) (δ t : ℝ) := 100000*(δ+T.Z t)

namespace Budget
variable (h : Budget T S δ)
include h

theorem continuous_price : Continuous (price T δ) :=
  (continuous_const.add h.balance.cZ).const_mul _

theorem positive_price (ht : t∈Icc 0 S) : 0≤price T δ t :=
  mul_nonneg (by norm_num) (add_nonneg h.tiny.pos.le (h.balance.slice t ht).Z_nn)

theorem small_price : 2*(∫ t in (0:ℝ)..S, price T δ t) ≤ 1 := by
  unfold price
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add
    intervalIntegrable_const (h.balance.cZ.intervalIntegrable ..),
    intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  linarith only [h.time,h.Z_bound,h.tiny.small,
    pow_le_of_le_one h.tiny.pos.le h.tiny.unit (by decide : 18≠0)]

theorem coefficients (ht : t∈Icc 0 S) :
    ∃ m, δ^3≤m ∧ (∀ s, 3/4<(T.w t).u s → |(T.p t).k s|≤m) ∧
    cost (128*m) (total (T.p t) (T.w t) (T.L t) (δ^3)) ≤ 40000*(δ+T.Z t) := by
  obtain ⟨m,z,p,k⟩ := h.scale ht
  have d := h.tiny.pos
  have i : 0≤m := le_trans (by positivity) z
  exact ⟨m,z,k,h.tiny.cost_bound (h.balance.slice t ht).Z_nn
    (by positivity) p.le (h.speed_bound ht)⟩

end Budget

end

/-! ## Absorb the coarse height allowance into the integrated coefficient -/

section
open Stress
variable {M : Stress.Motion} {S t s q x y a b m : ℝ} {V : ℝ → ℝ → ℝ}
variable {w : ℝ → Window} {δ u v l : ℝ}
variable {p : Jet} {U : Window} {L : ℝ}
variable {A B C D H R F K r f g d j : ℝ}
variable {T : Track} {Z P : ℝ}
namespace Tiny
variable (h : Tiny δ)
include h

theorem absorb {H J : ℝ} (u : 0≤H) (i : δ^10*H≤1) (j : 0≤J) (e : δ^5*J≤4)
    (p : P≤1) (o : 0≤l) (z : 0≤Z) (c : cost m l ≤ 40000*(δ+Z)) :
    expense δ H m l P J ≤ 100000*(δ+Z)*δ^76 := by
  have d := h.pos
  have s : δ^10*(H+2)≤3 := by
    linarith only [i,pow_le_one₀ d.le h.unit (n:=10)]
  have v : δ^15*(16*(H+2)*J+128*P) ≤ 320 := by
    have r := mul_le_mul s e (by positivity) (by norm_num)
    have q : δ^15*P≤1 := (mul_le_of_le_one_right (by positivity) p).trans
      (pow_le_one₀ d.le h.unit)
    linarith only [r,q]
  have y : δ^15*H≤1 := (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one d.le h.unit
    (by decide : 10≤15)) u).trans i
  have k : l≤factor m l := by
    unfold factor cost
    linarith only [o,sq_nonneg m,show 0≤m^4 by positivity,sq_nonneg l]
  have a : 0≤factor m l := o.trans k
  have t : δ^15*((16*(H+2)*J+128*P)*factor m l+H*l) ≤ 321*factor m l := by
    linarith only [mul_le_mul_of_nonneg_right v a,mul_le_mul_of_nonneg_right y o,k]
  have b : δ^85*321 ≤ 1 := by
    linarith only [pow_le_of_le_one d.le h.unit (by decide : 85≠0),h.small,d]
  have w : δ^85*321*factor m l ≤ 100000*(δ+Z) := by
    unfold factor
    linarith only [c,mul_le_of_le_one_left (cost_nn m o) b,
      pow_le_of_le_one d.le h.unit (by decide : 85≠0),d,z]
  unfold expense
  linear_combination δ^161*t + δ^76*w

end Tiny

end

end RelativeGraph

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.RelativeGraph.Budget.initial
#print axioms MigrationGeometry.Carrier.RelativeGraph.Budget.small
#print axioms MigrationGeometry.Carrier.RelativeGraph.Budget.small_bending
#print axioms MigrationGeometry.Carrier.RelativeGraph.Budget.P_bound
#print axioms MigrationGeometry.Carrier.RelativeGraph.Budget.J_bound
#print axioms MigrationGeometry.Carrier.RelativeGraph.Budget.Z_bound
#print axioms MigrationGeometry.Carrier.RelativeGraph.Budget.speed_bound
#print axioms MigrationGeometry.Carrier.RelativeGraph.Tiny.peak
#print axioms MigrationGeometry.Carrier.RelativeGraph.Budget.scale
#print axioms MigrationGeometry.Carrier.RelativeGraph.Tiny.cost_bound
#print axioms MigrationGeometry.Carrier.RelativeGraph.Budget.small_price
#print axioms MigrationGeometry.Carrier.RelativeGraph.Budget.coefficients
#print axioms MigrationGeometry.Carrier.RelativeGraph.Tiny.absorb

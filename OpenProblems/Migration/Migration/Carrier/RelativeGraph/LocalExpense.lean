import Migration.Carrier.RelativeGraph.LocalHeightWeight

/-! # Relative height at the initial and final times and through the cutoff edge -/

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

def total (p : Jet) (U : Window) (L b : ℝ) := ∫ s in (0:ℝ)..L, rate p U b s

theorem total_pos (h : Valid p U L a) (e : 0≤b) : 0≤total p U L b :=
  intervalIntegral.integral_nonneg h.pos.le (fun s _ => rate_nn _ _ e s)

theorem weighted_sum (h : Valid p U L a) {φ : ℝ → ℝ} (c : Continuous φ)
    (k : ∀ s∈Icc 0 L, φ s ≤ A*U.φ s+B*(U.W s*p.k s^2)+C*rate p U b s) :
    (∫ s in (0:ℝ)..L, φ s) ≤ A*U.J L+2*B*U.P p L+C*total p U L b := by
  have i : Continuous (fun s => A*U.φ s) := h.cφ.const_mul _
  have j : Continuous (fun s => B*(U.W s*p.k s^2)) := (h.cW.mul (p.ck.pow 2)).const_mul _
  have l := (rate_cont h b).const_mul C
  have z := intervalIntegral.integral_mono_on (μ:=volume) h.pos.le
    (c.intervalIntegrable _ _) (((i.add j).add l).intervalIntegrable _ _) k
  erw [intervalIntegral.integral_add ((i.add j).intervalIntegrable _ _) (l.intervalIntegrable _ _),
    intervalIntegral.integral_add (i.intervalIntegrable _ _) (j.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at z
  unfold Window.P Window.J total
  linarith only [z]

/-- An estimate restricted to the active region gives a bound in terms
of local length. Outside it the integrand must vanish. -/
theorem by_length (h : Valid p U L a) {φ : ℝ → ℝ} (c : Continuous φ) (u : 0≤A)
    (k : ∀ s∈Icc 0 L, 3/4<U.u s → φ s ≤ A*chip (U.u s)^2)
    (e : ∀ s∈Icc 0 L, U.u s≤3/4 → φ s=0) :
    (∫ s in (0:ℝ)..L, φ s) ≤ 16*A*U.J L := by
  have i : Continuous (fun s => 16*A*U.φ s) := h.cφ.const_mul _
  rw [Window.J,←intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on h.pos.le (c.intervalIntegrable _ _) (i.intervalIntegrable _ _) ?_
  intro s z
  rcases lt_or_ge (3/4) (U.u s) with v|v
  · apply (k s z v).trans
    linear_combination A * chip_mass U s
  rw [e s z v,Window.φ]
  positivity

end

/-! ## Pointwise margin estimate -/

section
open Stress
variable {M : Stress.Motion} {S t s q x y a b m : ℝ} {V : ℝ → ℝ → ℝ}
variable {w : ℝ → Window} {δ u v l : ℝ}
variable {p : Jet} {U : Window} {L : ℝ}
variable {A B C D H R F K r f g d j : ℝ}

theorem cost_nn (m : ℝ) (q : 0≤l) : 0≤cost m l := by unfold cost; positivity

def factor (m l : ℝ) := 1+cost m l

theorem factor_ge (m : ℝ) (q : 0≤l) : 1≤factor m l :=
  le_add_of_nonneg_right (cost_nn _ q)

/-- A single estimate covers both sides of the cutoff. The coefficient
of the last term only uses the normal force through its L¹ cost. -/
theorem edge_bound (n : 0≤x) (q : x≤1) (y : x≤16*j) (z : x≤8*u)
    (h : r^2+f^2≤H) (k : g^2≤8*K^2+2) (a : |F| * b≤v) (p : 0≤b)
    (i : 0≤l) (d : 0≤D) :
    cost m l*(D*x)*(r^2+f^2)+(1/2+80*m^2)*(D*x)*g^2 +
        |F| * b*(D*x)*(r^2+f^2) ≤
      D*(16*(H+2)*factor m l)*j+D*(64*factor m l)*(u*K^2)+D*H*v := by
  have t : 0≤H := le_trans (by positivity) h
  have s := cost_nn m i
  have c : 0≤factor m l := zero_le_one.trans (factor_ge _ i)
  have e : 1/2+80*m^2≤factor m l := by
    unfold factor cost
    nlinarith [sq_nonneg m,show 0≤m^4 by positivity,sq_nonneg l]
  have w : 0≤v := le_trans (by positivity) a
  have o : 0≤j := by linarith only [y,n]
  have g₁ : cost m l*x*(r^2+f^2) ≤ factor m l*(16*j)*H := by
    have f : cost m l≤factor m l := le_add_of_nonneg_left zero_le_one
    gcongr
  have g₂ : (1/2+80*m^2)*x*g^2 ≤ factor m l*(64*u*K^2+32*j) := by
    rw [mul_assoc]
    apply mul_le_mul e _ (by positivity) c
    linear_combination x*k + 8*K^2*z+2*y
  have g₃ : |F| * b*x*(r^2+f^2) ≤ v*H := by
    apply mul_le_mul _ h (by positivity) w
    exact (mul_le_of_le_one_right (by positivity) q).trans a
  linear_combination D * (g₁+g₂+g₃)

end

/-! ## The local comparison test and its initial energy -/

section
open Stress
variable {M : Stress.Motion} {S t s q x y a b m : ℝ} {V : ℝ → ℝ → ℝ}
variable {w : ℝ → Window} {δ u v l : ℝ}
variable {H B E : ℝ}

def sample (M : Stress.Motion) (w : ℝ → Window) (V : ℝ → ℝ → ℝ) (δ : ℝ) :=
  relative M V (localize w δ)

def gapSq (M : Stress.Motion) (V : ℝ → ℝ → ℝ) (t s : ℝ) :=
  (ord M t s-trace M V t s)^2+(tilt (cosT M t s) (sinT M t s) (proj M V 1 t s))^2

def Fits (M : Stress.Motion) (w : ℝ → Window) (V : ℝ → ℝ → ℝ) (t H : ℝ) :=
  ∀ s, 3/4<(w t).u s → gapSq M V t s≤H

structure Test (M : Stress.Motion) (w : ℝ → Window) (V : ℝ → ℝ → ℝ) (S δ : ℝ) : Prop where
  tiny : Tiny δ
  watch : Watch M w S (δ^4)
  trial : Trial V
  shallow : Shallow V (δ^3)

theorem Moving.trace_cont {X : ℝ → SectionData} (d : Moving M S X) (t : ℝ) :
    Continuous (fun s => (X t).measureE s/2) :=
  d.cont.comp (continuous_const.prodMk continuous_id)

namespace Test
variable (h : Test M w V S δ)
include h

theorem compare : Compare M S V := ⟨h.watch.toFlow,h.trial⟩

theorem moving : Moving M S (sample M w V δ) :=
  h.compare.moving (transported h.watch δ)

theorem window (ht : t∈Icc 0 S) : Valid (M.p t) (w t) (M.L t) (δ^4) := h.watch.win t ht

set_option maxRecDepth 4096 in
theorem start (e : 0≤H) (f : Fits M w V 0 H) :
    energy M (sample M w V δ) 0 ≤ 8*H*(M.track w).J 0 := by
  have a := h.window (show (0:ℝ)∈Icc 0 S from ⟨le_rfl,h.watch.dur.le⟩)
  have c : Continuous (fun s => (sample M w V δ 0).measureE s/2) :=
    h.moving.trace_cont 0
  suffices energy M (sample M w V δ) 0 ≤ 16*(H/2)*(w 0).J (M.L 0) by
    change _ ≤ 8*H*(w 0).J (M.L 0)
    linarith only [this]
  apply by_length a c (by positivity : 0≤H/2)
  · intro s _ u
    have j := pow_le_pow_of_le_one (chip_nn _) (chip_le (a.unit s).2)
      (by decide : 2≤200*2)
    change (chip ((w 0).u s)^200)^2 * gapSq M V 0 s / 2 ≤ _
    rw [←pow_mul]
    have k := mul_le_mul j (f s u) (by unfold gapSq; positivity) (sq_nonneg _)
    exact (div_le_div_of_nonneg_right k (by norm_num : (0:ℝ)≤2)).trans_eq (by ring)
  intro s _ u
  change (chip ((w 0).u s)^200)^2 * gapSq M V 0 s / 2 = _
  rw [chip_off u]
  norm_num

end Test

end

/-! ## Pointwise observation with a quantified edge margin -/

section
open Stress
variable {M : Stress.Motion} {S t s q x y a b m : ℝ} {V : ℝ → ℝ → ℝ}
variable {w : ℝ → Window} {δ u v l : ℝ}
variable {H B E : ℝ}
namespace Test
variable (h : Test M w V S δ)
include h

theorem final (e : 0≤H) (f : Fits M w V S H)
    (r : (M.track w).P S < 1/64) (z : (w S).u s=1) (a : s∈Icc 0 (M.L S)) :
    (ord M S s-trace M V S s)^2 ≤ 8*energy M (sample M w V δ) S +
      16*(δ^176*H)*(M.track w).J S := by
  have k : S∈Icc 0 S := ⟨h.watch.dur.le,le_rfl⟩
  have l := long_enough (h.window k) (pow_le_one₀ h.tiny.pos.le h.tiny.unit)
    r (show 3/4<(w S).u s by rw [z]; norm_num)
  have j := h.compare.observe (transported h.watch δ) l a (center_value δ z)
    (fun y _ => h.tiny.unit_slope h.watch k y)
  apply j.trans
  apply add_le_add le_rfl
  have cr : Continuous (fun y => ord M S y - trace M V S y) :=
    ((Complex.continuous_im.comp h.watch.cx).sub
      (h.compare.ctrace h.trial.height)).comp ((continuous_const (y:=S)).prodMk continuous_id)
  have ce : Continuous ((localize w δ).e S) :=
    (transported h.watch δ).ce.comp ((continuous_const (y:=S)).prodMk continuous_id)
  have c : Continuous (fun y => (localize w δ).e S y^2*(ord M S y-trace M V S y)^2) :=
    (ce.pow 2).mul (cr.pow 2)
  apply by_length (h.window k) c (by positivity : 0≤δ^176*H)
  · intro y _ u
    have d : (ord M S y-trace M V S y)^2 ≤ H :=
      (le_add_of_nonneg_right (sq_nonneg _)).trans (f y u)
    change (δ^88*chip ((w S).u y))^2*_ ≤ _
    linear_combination (δ^176*chip ((w S).u y)^2)*d
  intro y _ u
  simp [localize,chip_off u]

end Test

end

/-! ## Estimate the margin using only a coarse height and slope bound -/

section
open Stress
variable {M : Stress.Motion} {S t s q x y a b m : ℝ} {V : ℝ → ℝ → ℝ}
variable {w : ℝ → Window} {δ u v l : ℝ}
variable {H B E : ℝ}
namespace Test
variable (h : Test M w V S δ)
include h

set_option maxRecDepth 4096 in
theorem point (ht : t∈Icc 0 S) (e : 0≤H) (f : Fits M w V t H)
    (i : 0≤l) (m s : ℝ) :
    (sample M w V δ t).remainder m l (δ^3) s ≤
      (δ^176*(16*(H+2)*factor m l))*(w t).φ s+
      (δ^176*(64*factor m l))*((w t).W s*(M.p t).k s^2)+
      (δ^176*H)*rate (M.p t) (w t) (δ^3) s := by
  have j := h.window ht
  have b := h.tiny.triple
  rcases le_or_gt ((w t).u s) (3/4) with u|u
  · have o := (inactive δ u).2.2.2.2
    have nd := h.tiny.pos
    have r := rate_nn (M.p t) (w t) b.1 s
    have c := (factor_ge m i).trans' zero_le_one
    have p : 0≤(w t).φ s := sq_nonneg _
    have q := j.W_pos s
    have w₀ : (sample M w V δ t).e s=0 := o
    rw [SectionData.remainder,edge,w₀]
    simp only [zero_pow (by decide : 2≠0),mul_zero,zero_mul,add_zero]
    positivity
  have o := (h.compare.jets (localize w δ) ht b h.shallow s).2
  have y := (j.unit s).2
  have r := rate_on (M.p t) b.1 u.le
  have v : |M.F t s| * δ^3 ≤ rate (M.p t) (w t) (δ^3) s :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg _)) (abs_nonneg _)).trans r
  have a : (sample M w V δ t).e s^2=δ^176*chip ((w t).u s)^2 := by
    change (δ^88 * chip ((w t).u s))^2 = _
    rw [mul_pow,←pow_mul]
  rw [SectionData.remainder,edge,a]
  exact edge_bound (sq_nonneg _) (pow_le_one₀ (chip_nn _) (chip_le y)) (chip_mass _ _)
    (chip_stress j s) (r:=(sample M w V δ t).r s) (f:=(sample M w V δ t).f s)
    (f s u) o v b.1 i (by positivity)

end Test

end

/-! ## A full differential inequality with explicit coefficients -/

section
open Stress
variable {M : Stress.Motion} {S t s q x y a b m : ℝ} {V : ℝ → ℝ → ℝ}
variable {w : ℝ → Window} {δ u v l : ℝ}
variable {H B E : ℝ}

def expense (δ H m l P J : ℝ) :=
  δ^176*((16*(H+2)*J+128*P)*factor m l+H*l)

def toll (M : Stress.Motion) (w : ℝ → Window) (δ t : ℝ) :=
  total (M.p t) (w t) (M.L t) (δ^3)

namespace Test
variable (h : Test M w V S δ)
include h

theorem toll_nn (ht : t∈Icc 0 S) : 0≤toll M w δ t :=
  total_pos (h.window ht) h.tiny.triple.1

theorem expense_bound (ht : t∈Ioo 0 S) (e : 0≤H) (f : Fits M w V t H) (m : ℝ) :
    (∫ s in (0:ℝ)..M.L t, (sample M w V δ t).remainder m (toll M w δ t) (δ^3) s) ≤
      expense δ H m (toll M w δ t) ((M.track w).P t) ((M.track w).J t) := by
  have k := Ioo_subset_Icc_self ht
  have c := (h.moving.space t ht).margin m (toll M w δ t) (δ^3)
  have a := weighted_sum (h.window k) c (fun s _ => h.point k e f (h.toll_nn k) m s)
  apply a.trans_eq
  simp only [expense,Track.P,Track.J,Motion.track,toll]
  ring

theorem inequality (ht : t∈Ioo 0 S) (e : 0≤H) (f : Fits M w V t H)
    (p : (M.track w).P t < 1/64) (z : δ^3≤m)
    (k : ∀ s, 3/4<(w t).u s → |M.K t s|≤m) :
    deriv (energy M (sample M w V δ)) t ≤
      2*cost (128*m) (toll M w δ t) * energy M (sample M w V δ) t +
        expense δ H (128*m) (toll M w δ t) ((M.track w).P t) ((M.track w).J t) := by
  have i := Ioo_subset_Icc_self ht
  refine (h.compare.growth (transported h.watch δ) ht h.tiny.triple h.shallow z
    (fun a s _ => short_off h.tiny h.watch i p a s) (rate_cont (h.window i) (δ^3))
    (fun s _ => rate_nn _ _ h.tiny.triple.1 s) (le_refl (toll M w δ t)) ?_).trans
    (add_le_add le_rfl (h.expense_bound ht e f _))
  intro s _
  rcases le_or_gt ((w t).u s) (3/4) with v|v
  · exact Or.inl (inactive δ v)
  exact Or.inr (h.tiny.on_window h.watch i z v (k s v))

end Test

end

/-! ## Only height needs a coarse bound after the initial time -/

section
open Stress
variable {M : Stress.Motion} {S t s q x y a b m : ℝ} {V : ℝ → ℝ → ℝ}
variable {w : ℝ → Window} {δ u v l : ℝ}
variable {H B E : ℝ}
namespace Test
variable (h : Test M w V S δ)
include h

/-- The slope term is bounded by the unit tangent of the actual curve
and the small slope of the reference, regardless of the orientation. -/
theorem coarse (ht : t∈Icc 0 S)
    (f : ∀ s, 3/4<(w t).u s → |ord M t s-trace M V t s| ≤ B) :
    Fits M w V t (B^2+4) := by
  intro s v
  have k := (h.compare.jets (localize w δ) ht h.tiny.triple h.shallow s).1
  have d := pow_le_pow_left₀ (abs_nonneg _) (f s v) 2
  rw [sq_abs] at d
  exact add_le_add d k

end Test

end

end RelativeGraph

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.RelativeGraph.by_length
#print axioms MigrationGeometry.Carrier.RelativeGraph.weighted_sum
#print axioms MigrationGeometry.Carrier.RelativeGraph.edge_bound
#print axioms MigrationGeometry.Carrier.RelativeGraph.Test.start
#print axioms MigrationGeometry.Carrier.RelativeGraph.Test.final
#print axioms MigrationGeometry.Carrier.RelativeGraph.Test.point
#print axioms MigrationGeometry.Carrier.RelativeGraph.Test.inequality
#print axioms MigrationGeometry.Carrier.RelativeGraph.Test.coarse

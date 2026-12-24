import Migration.Carrier.ChartRegularity.ConjugateEquation

/-! # Interior spatial gain for a divergence-form conjugate heat equation -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace OppositeHeat

section
open Junction Modulation Reconstruction Wiener Evolution Frequency LongPeriod CellFourier
open Smoothing ChartRegularity
variable {a b c d t x D K C w r : ℝ} {j : ℕ} {n : ℤ}
variable {u v : ℝ → ℂ} {α : ℝ → ℝ} {X V F G H Y : ℝ → ℝ → ℂ}
variable {f g : ℝ → ℝ → ℝ} {Φ : Correction.Fields}

/-- On each nonzero mode the source contains one power of the frequency.
Only the second power appears in the principal part. -/
theorem forward (l : a<c) (q : t∈Icc c b) (p : 0<D) (z : 1≤r) (j : 0≤w)
    (m : 0≤K) (e : ∀ s∈Icc a b, D≤α s)
    (h : ∀ s∈Icc a b, HasDerivWithinAt u (v s - (α s * r^2) • u s) (Icc a b) s)
    (i : ∀ s∈Icc a b, w * ‖u s‖ ≤ K) (g : ∀ s∈Icc a b, w * ‖v s‖ ≤ r*C) :
    w * (r*‖u t‖) ≤ ((b-a)*C+K)/(D*(c-a)) := by
  have a₀ := cutoff_bound (v:=v) l p (sq_nonneg _) j e h i g q
  rw [le_div_iff₀ (mul_pos p (sub_pos.mpr l))] at a₀ ⊢
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le z)
  calc
    _ = w * (r^2 * ‖u t‖) * (D * (c-a)) := by ring
    _ ≤ _ := a₀
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right z m]

theorem backwards (l : d<b) (q : t∈Icc a d) (p : 0<D) (z : 1≤r) (j : 0≤w)
    (m : 0≤K) (e : ∀ s∈Icc a b, D≤ -α s)
    (h : ∀ s∈Icc a b, HasDerivWithinAt u (v s - (α s * r^2) • u s) (Icc a b) s)
    (i : ∀ s∈Icc a b, w * ‖u s‖ ≤ K) (g : ∀ s∈Icc a b, w * ‖v s‖ ≤ r*C) :
    w * (r*‖u t‖) ≤ ((b-a)*C+K)/(D*(b-d)) := by
  have y : MapsTo (fun v => -v) (Icc (-b) (-a)) (Icc a b) :=
    fun _ k => ⟨le_neg.mpr k.2,neg_le.mpr k.1⟩
  have u' (s : ℝ) (k : s∈Icc (-b) (-a)) :
      HasDerivWithinAt (fun x => u (-x))
        (-v (-s) - (-α (-s)*r^2) • u (-s)) (Icc (-b) (-a)) s := by
    apply ((h _ (y k)).scomp s (hasDerivAt_id' s).neg.hasDerivWithinAt y).congr_deriv
    simp [neg_mul, sub_eq_add_neg]
  have r₀ := forward (u:=fun s => u (-s)) (v:=fun s => -v (-s)) (α:=fun s => -α (-s))
    (neg_lt_neg l) (show -t∈Icc (-d) (-a) from ⟨neg_le_neg q.2,neg_le_neg q.1⟩)
    p z j m (fun s k => e _ (y k)) u' (fun s k => i _ (y k))
    (C:=C) (fun s k => by rw [norm_neg]; exact g _ (y k))
  simpa only [neg_neg,neg_sub_neg] using r₀

end

/-! ## Projecting a classical divergence-form equation to each angular mode -/

section
open Junction Modulation Reconstruction Wiener Evolution Frequency LongPeriod CellFourier
open Smoothing ChartRegularity
variable {a b c d t x D K C w r : ℝ} {j : ℕ} {n : ℤ}
variable {u v : ℝ → ℂ} {α : ℝ → ℝ} {X V F G H Y : ℝ → ℝ → ℂ}
variable {f g : ℝ → ℝ → ℝ} {Φ : Correction.Fields}
open ArcGauge

theorem strip_cont {E : Type} [NormedAddCommGroup E] {Z : ℝ → ℝ → E}
    (p : b<0) (h : OnPast Z) : Continuous (family a b Z) := by
  refine continuous_iff_continuousAt.mpr fun y => ?_
  exact (h _ (y.1.2.2.trans_lt p) y.2).comp (f:=fun z : Cylinder a b => ((z.1:ℝ),z.2))
    (by fun_prop)

def HeatModes (a b : ℝ) (α : ℝ → ℝ) (X F : ℝ → ℝ → ℂ) :=
  ∀ (n : ℤ) t, t∈Icc a b → HasDerivWithinAt (fun s => cf 0 (X s) n)
    (symbol 0 n*Complex.I*cf 0 (F t) n - (α t*|(n:ℝ)|^2) • cf 0 (X t) n) (Icc a b) t

theorem transport_modes (p : b<0) (c : OnPast X) (d : OnPast V) (k : DT X V)
    (i : DQ X Y) (u : OnPast Y) (r : DQ Y H) (w : OnPast H)
    (f : DQ F G) (g : OnPast G) (s : ∀ t<0, Frequency.Cyclic (X t))
    (e : ∀ t<0, Frequency.Cyclic (F t))
    (l : ∀ t<0, ∀ x, V t x = (α t:ℂ)*H t x + G t x) :
    HeatModes a b α X F := by
  intro n t q
  have z := q.2.trans_lt p
  apply (cf_time (X:=X) (strip_cont p c) (strip_cont p d)
    (fun v h x => (k _ (h.2.trans_lt p) x).hasDerivWithinAt) q n).congr_deriv
  have y : V t = fun x => G t x - (-α t) • H t x := by
    ext1 x
    simp [l t z x,add_comm]
  have j := cyclic_zero.mpr (s t z)
  rw [y,cf_difference (g.slice z) (w.slice z),
    cf_deriv (cyclic_zero.mpr (e t z)) (f t z) (g.slice z),
    cf_deriv (j.derivative (i t z)) (r t z) (w.slice z),
    cf_deriv j (i t z) (u.slice z),sq_abs,symbol,add_zero]
  simp only [Complex.real_smul,Complex.ofReal_neg,Complex.ofReal_mul,Complex.ofReal_pow]
  linear_combination (α t:ℂ) * ((n:ℝ):ℂ)^2 * cf 0 (X t) n * Complex.I_sq

end

/-! ## Summing the angular estimates on every compact interior window -/

section
open Junction Modulation Reconstruction Wiener Evolution Frequency LongPeriod CellFourier
open Smoothing ChartRegularity
variable {a b c d t x D K C w r : ℝ} {j : ℕ} {n : ℤ}
variable {u v : ℝ → ℂ} {α : ℝ → ℝ} {X V F G H Y : ℝ → ℝ → ℂ}
variable {f g : ℝ → ℝ → ℝ} {Φ : Correction.Fields}
open ArcGauge

theorem interior_gain (l : a<c) (m : c≤d) (r : d<b) (p : 0<D)
    (o : (∀ t∈Icc a b, D≤α t) ∨ (∀ t∈Icc a b, D≤ -α t))
    (h : HeatModes a b α X F) (e : ∀ t∈Icc a b, Frequency.Cyclic (X t))
    (u : Absolute a b j X) (v : Absolute a b j F) : Absolute c d (j+1) X := by
  have s : Icc c d ⊆ Icc a b := Icc_subset_Icc l.le r.le
  obtain ⟨A,g,w⟩ := u.bounds
  obtain ⟨B,k,y⟩ := v.bounds
  let δ := min (c-a) (b-d)
  have z : 0 < δ := lt_min (sub_pos.mpr l) (sub_pos.mpr r)
  have a₀ (n) := add_nonneg
    (mul_nonneg (sub_nonneg.mpr (l.le.trans (m.trans r.le))) (y n).1) (w n).1
  have f : Summable (fun n => ((b-a)*B n + A n)/(D*δ)) := by
    simp only [div_eq_mul_inv]
    exact ((k.mul_left (b-a)).add g).mul_right _
  apply multiplier_gain (u.restrict s).spatial.cont (fun _ k => e _ (s k)) f
    (fun n => div_nonneg (a₀ n) (mul_pos p z).le)
  intro n hn t ht
  have E (s : ℝ) (hs : s∈Icc a b) :
      wt n^j * ‖symbol 0 n * Complex.I * cf 0 (F s) n‖ ≤ |(n:ℝ)| * B n := by
    rw [norm_mul,norm_mul,symbol_norm,Complex.norm_I,mul_one,freq,add_zero,mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((y n).2 _ hs) (abs_nonneg _)
  rw [pow_one]
  have W := pow_nonneg (wt_pos n).le j
  rcases o with o|o
  · have U : t∈Icc c b := ⟨ht.1,ht.2.trans r.le⟩
    apply le_trans (forward (u:=fun s => cf 0 (X s) n)
      (v:=fun s => symbol 0 n * Complex.I * cf 0 (F s) n)
      l U p (abs_mode hn) W (w n).1 o (h n) (w n).2 E)
    exact div_le_div_of_nonneg_left (a₀ n) (mul_pos p z)
      (mul_le_mul_of_nonneg_left (min_le_left _ _) p.le)
  have U : t∈Icc a d := ⟨l.le.trans ht.1,ht.2⟩
  apply le_trans (backwards (u:=fun s => cf 0 (X s) n)
    (v:=fun s => symbol 0 n * Complex.I * cf 0 (F s) n)
    r U p (abs_mode hn) W (w n).1 o (h n) (w n).2 E)
  exact div_le_div_of_nonneg_left (a₀ n) (mul_pos p z)
    (mul_le_mul_of_nonneg_left (min_le_right _ _) p.le)

end

/-! ## A full derivative on the interior for a conjugate heat equation -/

section
open Junction Modulation Reconstruction Wiener Evolution Frequency LongPeriod CellFourier
open Smoothing ChartRegularity
variable {a b c d t x D K C w r : ℝ} {j : ℕ} {n : ℤ}
variable {u v : ℝ → ℂ} {α : ℝ → ℝ} {X V F G H Y : ℝ → ℝ → ℂ}
variable {f g : ℝ → ℝ → ℝ} {Φ : Correction.Fields}
open ArcGauge

/-- The real and imaginary projections may use opposite ends of the same slab.
There is no smallness or growth assumption outside it. -/
theorem conjugate_gain (p : b<0) (l : a<c) (m : c≤d) (r : d<b)
    (u : First X V Y) (y : DQ Y H) (v : OnPast H)
    (f : DQ F G) (g : OnPast G) (s : ∀ t<0, Frequency.Cyclic (X t))
    (e : ∀ t<0, Frequency.Cyclic (F t))
    (k : ∀ t<0, ∀ x, V t x = (α t:ℂ)*conj (H t x) + G t x)
    (z : 0<D) (w : ∀ t∈Icc a b, D≤α t)
    (i : Absolute a b j X) (o : Absolute a b j F) : Absolute c d (j+1) X := by
  have A : Absolute c d (j+1) (fun t x => X t x + conj (X t x)) := by
    apply interior_gain l m r z (Or.inl w) _
      (fun t h x => by simp only [s t (h.2.trans_lt p) x]) (i.add i.conj) (o.add o.conj)
    apply transport_modes p (u.cont.add u.cont.conjugate) (u.ct.add u.ct.conjugate)
      (fun t h x => (u.time t h x).add (derivative_conj (u.time t h x)))
      (fun t h x => (u.space t h x).add (derivative_conj (u.space t h x)))
      (u.cq.add u.cq.conjugate) (fun t h x => (y t h x).add (derivative_conj (y t h x)))
      (v.add v.conjugate) (fun t h x => (f t h x).add (derivative_conj (f t h x)))
      (g.add g.conjugate)
      (fun t h x => by simp only [s t h x]) (fun t h x => by simp only [Pi.add_apply,e t h x])
    intro t h x
    simp [k t h x]
    ring
  have B : Absolute c d (j+1) (fun t x => X t x - conj (X t x)) := by
    apply interior_gain (α:=fun t => -α t) l m r z
      (Or.inr (fun t h => by simpa using w t h)) _
      (fun t h x => by simp only [s t (h.2.trans_lt p) x]) (i.sub i.conj) (o.sub o.conj)
    apply transport_modes p (u.cont.sub u.cont.conjugate) (u.ct.sub u.ct.conjugate)
      (fun t h x => (u.time t h x).sub (derivative_conj (u.time t h x)))
      (fun t h x => (u.space t h x).sub (derivative_conj (u.space t h x)))
      (u.cq.sub u.cq.conjugate) (fun t h x => (y t h x).sub (derivative_conj (y t h x)))
      (v.sub v.conjugate) (fun t h x => (f t h x).sub (derivative_conj (f t h x)))
      (g.sub g.conjugate)
      (fun t h x => by simp only [s t h x]) (fun t h x => by simp only [Pi.sub_apply,e t h x])
    intro t h x
    simp [k t h x]
    ring
  apply ((A.add B).mul (.const (2:ℂ)⁻¹)).agree
  intro t _ x
  ring

end

end OppositeHeat

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.OppositeHeat.forward
#print axioms MigrationGeometry.Carrier.OppositeHeat.backwards
#print axioms MigrationGeometry.Carrier.OppositeHeat.strip_cont
#print axioms MigrationGeometry.Carrier.OppositeHeat.transport_modes
#print axioms MigrationGeometry.Carrier.OppositeHeat.interior_gain
#print axioms MigrationGeometry.Carrier.OppositeHeat.conjugate_gain

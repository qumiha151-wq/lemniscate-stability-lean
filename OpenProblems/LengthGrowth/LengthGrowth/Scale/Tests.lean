import LengthGrowth.Scale.Gates

/-! Pointwise criteria for the comparison and the length estimates. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Scale
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

open Real MeasureTheory
open scoped Interval

open scoped RealInnerProductSpace

/-- The same three pointwise tests apply to the value of the density
and to the negative rate after subtracting the spatial flux. -/
structure Test (δ ε M : ℝ) (e f : ℝ → ℝ) (r x w : ℝ) : Prop where
  low : load e r x ≤ ε → ave f r x ≤ w
  high : δ ≤ load e r x → 0 ≤ w
  middle : ε ≤ load e r x → load e r x ≤ δ → -M * vol f r x ≤ w

namespace Choice
variable {a b δ ε r M : ℝ} {e f : ℝ → ℝ} (h : Choice a b δ ε)
    (ce : Continuous e) (ne : ∀ x, 0 ≤ e x) (hr : 0 < r)
    (cf : Continuous f) (nf : ∀ x, 0 ≤ f x) (hm : 0 ≤ M)
include h ce ne hr cf nf hm

theorem local_bound {x w : ℝ} (g : Test δ ε M e f r x w) :
    core e f a r x - M*(fine e f a b r x - base e f a r x) ≤ w := by
  have p := mul_nonneg hm (h.positive ce ne hr cf nf x)
  rcases le_total (load e r x) ε with l|l
  · exact (sub_le_self _ p).trans ((h.kernel_cost ce cf nf x r).trans (g.low l))
  obtain ⟨u,v⟩ := h.empty ce ne hr l f
  rcases le_total δ (load e r x) with q|q
  · exact (sub_le_self _ p).trans (v.le.trans (g.high q))
  rw [v,u,(h.full ce ne hr q f).1]
  linarith only [g.middle l q]

theorem payment {L : ℝ} (hl : 0 ≤ L)
    (pe : Function.Periodic e L) (pf : Function.Periodic f L)
    {w : ℝ → ℝ} (cw : Continuous w) (g : ∀ x : ℝ, Test δ ε M e f r x (w x)) :
    0 ≤ (∫ x in (0:ℝ)..L, w x) + expense b (2*M) (2*r) (portion L a e f) := by
  have a1 := c_core ce cf a r
  have a2 : Continuous (fun x => fine e f a b r x - base e f a r x) :=
    (c_fine ce cf a b r).sub (c_base ce cf a r)
  have a3 : Continuous (fun x => M*(fine e f a b r x-base e f a r x)) := a2.const_mul M
  have z : (∫ x in (0:ℝ)..L, core e f a r x - M*(fine e f a b r x-base e f a r x))
      ≤ (∫ x in (0:ℝ)..L, w x) :=
    intervalIntegral.integral_mono_on hl ((a1.sub a3).intervalIntegrable ..)
      (cw.intervalIntegrable ..) (fun x _ => h.local_bound ce ne hr cf nf hm (g x))
  rw [intervalIntegral.integral_sub (a1.intervalIntegrable ..) (a3.intervalIntegrable ..),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_sub
      ((c_fine ce cf a b r).intervalIntegrable ..) ((c_base ce cf a r).intervalIntegrable ..),
    total_core ce cf hl pe pf,total_fine ce cf hl pe pf,total_base ce cf hl pe pf] at z
  unfold expense
  linarith only [z]
end Choice

end

section

open Real MeasureTheory
open scoped Interval

open scoped RealInnerProductSpace

namespace Choice
variable {a b δ ε r M L : ℝ} {e f : ℝ → ℝ} (h : Choice a b δ ε)
    (ce : Continuous e) (ne : ∀ x, 0 ≤ e x) (hr : 0 < r)
    (hl : 0 ≤ L) (pe : Function.Periodic e L) (hm : 0 ≤ M)
include h ce ne hr hl pe hm

theorem radial_length {w : ℝ → ℝ} (cw : Continuous w)
    (low : ∀ x, load e r x ≤ δ → w x ≤ M*r*vol e r x)
    (high : ∀ x, δ ≤ load e r x → w x ≤ 0) :
    (∫ x in (0:ℝ)..L, w x) ≤ M * (2*r) * layer b (2*r) (portion L a e e) := by
  have d : (∫ x in (0:ℝ)..L, w x) ≤ ∫ x in (0:ℝ)..L, (M*r) * fine e e a b r x := by
    apply intervalIntegral.integral_mono_on hl (cw.intervalIntegrable ..)
      (((c_fine ce ce a b r).const_mul _).intervalIntegrable ..)
    intro x _
    rcases le_total (load e r x) δ with v|v
    · rw [(h.full ce ne hr v e).1]
      exact low x v
    exact (high x v).trans (mul_nonneg (by positivity) (h.fine_nonneg e ne r x).1)
  rw [intervalIntegral.integral_const_mul,total_fine ce ce hl pe pe] at d
  linarith only [d]

theorem time_length (cf : Continuous f) (nf : ∀ x, 0 ≤ f x) (pf : Function.Periodic f L)
    {w : ℝ → ℝ} (cw : Continuous w)
    (low : ∀ x, load e r x ≤ δ → w x ≤ M*r^2*(vol f r x + f x) + 1/(32*r^4))
    (high : ∀ x, δ ≤ load e r x → w x ≤ 0) :
    (∫ x in (0:ℝ)..L, w x) ≤ M * (2*r)^2 * layer b (2*r) (portion L a e f) +
      L/(2*(2*r)^4) := by
  have d := c_fine ce cf a b r
  have z := c_side ce cf a b r
  have t : Continuous (fun x => M*r^2*(fine e f a b r x + side e f a b r x)) :=
    (d.add z).const_mul _
  have g : (∫ x in (0:ℝ)..L, w x) ≤ ∫ x in (0:ℝ)..L,
      M*r^2*(fine e f a b r x + side e f a b r x) + 1/(32*r^4) := by
    apply intervalIntegral.integral_mono_on hl (cw.intervalIntegrable ..)
      ((t.add_const _).intervalIntegrable ..)
    intro x _
    rcases le_total (load e r x) δ with v|v
    · rw [(h.full ce ne hr v f).1,(h.full ce ne hr v f).2]
      exact low x v
    obtain ⟨l,u⟩ := h.fine_nonneg e nf r x
    exact (high x v).trans (by positivity)
  have n : 0 ≤ layer b (2*r) (portion L a e f) := by
    rw [← total_side ce cf hl a b r]
    exact intervalIntegral.integral_nonneg_of_forall hl (fun x => (h.fine_nonneg e nf r x).2)
  rw [intervalIntegral.integral_add (t.intervalIntegrable ..)
    (continuous_const.intervalIntegrable ..),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (d.intervalIntegrable ..) (z.intervalIntegrable ..),
    total_fine ce cf hl pe pf, total_side ce cf hl,
    intervalIntegral.integral_const,smul_eq_mul,sub_zero] at g
  have eq : L * (1/(32*r^4)) = L/(2*(2*r)^4) := by field_simp; norm_num
  rw [eq] at g
  linarith only [g,mul_nonneg (mul_nonneg hm (sq_nonneg r)) n]

end Choice

end

section

open Real MeasureTheory
open scoped Interval

open scoped RealInnerProductSpace

def portions (a : ℝ) (L : ℝ → ℝ) (e f : ℝ → ℝ → ℝ) (t R : ℝ) :=
  portion (L t) a (e t) (f t) R

theorem joint_portions {e f : ℝ → ℝ → ℝ} {L : ℝ → ℝ}
    (cl : Continuous L) (ce : Joint e) (cf : Joint f) (a : ℝ) :
    Joint (portions a L e f) := by
  have k : Continuous (fun z : (ℝ × ℝ) × ℝ => box (e z.1.1) z.1.2 z.2) := by
    simp only [box_eq,vol]
    apply ((continuous_snd.comp continuous_fst).pow 2).mul
    apply c_int (f:=fun (z : (ℝ × ℝ) × ℝ) u => e z.1.1 (z.2-z.1.2*u))
    exact ce.comp (((continuous_fst.comp continuous_fst).comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).sub
      (((continuous_snd.comp continuous_fst).comp continuous_fst).mul continuous_snd)))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f:=fun z : ℝ × ℝ => part (e z.1) (f z.1) a z.2)
    (((c_cut a).comp k).mul (cf.comp
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd))) (cl.comp continuous_fst)

theorem portion_nn {L a : ℝ} {e f : ℝ → ℝ} (hl : 0 ≤ L) (ha : 0 < a)
    (nf : ∀ x, 0 ≤ f x) (r : ℝ) : 0 ≤ portion L a e f r :=
  intervalIntegral.integral_nonneg_of_forall hl fun _ => mul_nonneg (cut01 ha _).1 (nf _)

theorem portion_cap {L a : ℝ} {e f : ℝ → ℝ} (hl : 0 ≤ L) (ha : 0 < a)
    (ce : Continuous e) (cf : Continuous f) (nf : ∀ x, 0 ≤ f x) (r : ℝ) :
    portion L a e f r ≤ ∫ x in (0:ℝ)..L, f x :=
  intervalIntegral.integral_mono_on hl ((right (c_part ce cf a) r).intervalIntegrable ..)
    (cf.intervalIntegrable ..) (fun _ _ => mul_le_of_le_one_left (nf _) (cut01 ha _).2)

theorem account_cap {L : ℝ → ℝ} {e f : ℝ → ℝ → ℝ} {a E₀ S : ℝ}
    (ha : 0 < a) (cl : Continuous L) (ce : Joint e) (cf : Joint f)
    (hl : ∀ t ∈ Icc 0 S, 0 ≤ L t)
    (ne : ∀ t ∈ Icc 0 S, ∀ x, 0 ≤ e t x) (nf : ∀ t ∈ Icc 0 S, ∀ x, 0 ≤ f t x)
    {t : ℝ} (ht : t ∈ Icc 0 S)
    (energy : (∫ x in (0:ℝ)..L t, e t x) +
      (∫ s in (0:ℝ)..t, ∫ x in (0:ℝ)..L s, f s x) ≤ E₀) (R : ℝ) :
    account (portions a L e e) (portions a L e f) t R ≤ E₀ := by
  have c : Continuous (fun s => ∫ x in (0:ℝ)..L s, f s x) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (f:=f) cf cl
  apply le_trans _ energy
  refine add_le_add (portion_cap (hl t ht) ha (right ce _) (right ce _) (ne t ht) R) ?_
  apply intervalIntegral.integral_mono_on ht.1
    ((left (joint_portions cl ce cf a) R).intervalIntegrable ..) (c.intervalIntegrable ..)
  intro s hs
  have h : s ∈ Icc (0:ℝ) S := ⟨hs.1,hs.2.trans ht.2⟩
  exact portion_cap (hl s h) ha (right ce _) (right cf _) (nf s h) R

theorem small_full {e : ℝ → ℝ} {L a m r : ℝ} (ce : Continuous e)
    (ha : 0 < a) (hr : 0 ≤ r) (h : ∀ s, e s ≤ m^2/2) (sm : (r*m)^2 ≤ a) :
    portion L a e e r = ∫ s in (0:ℝ)..L, e s := by
  apply intervalIntegral.integral_congr
  intro s _
  have l : (∫ x in s-r..s+r, e x) ≤ ∫ _x in s-r..s+r, m^2/2 :=
    intervalIntegral.integral_mono_on (by linarith) (ce.intervalIntegrable ..)
      (continuous_const.intervalIntegrable ..) (fun x _ => h x)
  rw [intervalIntegral.integral_const, smul_eq_mul] at l
  have u : box e r s ≤ a := by
    unfold box
    linarith only [sm,mul_le_mul_of_nonneg_left l hr]
  unfold part
  rw [cut_lo ha u,one_mul]

theorem initial_large {e : ℝ → ℝ} {L r : ℝ} (ce : Continuous e) (ne : ∀ x, 0 ≤ e x)
    (pe : Function.Periodic e L) (hl : 0 < L) (hr : 2*L ≤ r) (x : ℝ) :
    r * (∫ y in (0:ℝ)..L, e y) ≤ 16 * load e r x := by
  have p : 0 < r := by linarith
  have w := core_bound ce ne (x:=x) (y:=x) p hl.le (show 0 ≤ (1:ℝ)/2 by norm_num)
    (by rw [sub_self,abs_zero];linarith)
  have j : (∫ y in x..x+L, e y) ≤ (∫ y in x-L..x+L, e y) :=
    intervalIntegral.integral_mono_interval (by linarith) (by linarith) le_rfl
      (Eventually.of_forall ne) (ce.intervalIntegrable ..)
  rw [pe.intervalIntegral_add_eq x 0,zero_add] at j
  linarith only [mul_le_mul_of_nonneg_left j p.le,w]

end

end LengthGrowth.Scale

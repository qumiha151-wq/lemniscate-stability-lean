import Migration.Carrier.RelativeGraph.StressBudget

/-! # An initial-data comparison for every point on an immersed free flow -/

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
variable {H B E : ℝ}
namespace Test
variable (h : Test M w V S δ)
include h
variable (p : Budget (M.track w) S δ)
include p

theorem step (ht : t∈Ioo 0 S) (e : 0≤H) (u : δ^10*H≤1) (f : Fits M w V t H) :
    deriv (energy M (sample M w V δ)) t ≤
      price (M.track w) δ t * (energy M (sample M w V δ) t+δ^76) := by
  have i := Ioo_subset_Icc_self ht
  have o := p.P_small i
  have z : 0≤(M.track w).Z t := (h.window i).Z_nn
  have d := h.tiny.pos
  obtain ⟨m,b,k,c⟩ := p.coefficients i
  have a := h.tiny.absorb e u ((h.window i).J_nn) (p.J_bound i)
    (o.le.trans (by norm_num)) (h.toll_nn i) z c
  apply (h.inequality ht e f o b k).trans
  rw [mul_add]
  refine add_le_add (mul_le_mul_of_nonneg_right ?_ (h.moving.nonneg i)) a
  change cost (128*m) (toll M w δ t) ≤ _ at c
  unfold price
  linarith only [c,z,d]

theorem energy_bound (e : 0≤H) (u : δ^10*H≤1) (f : ∀ t∈Ioo 0 S, Fits M w V t H)
    (i : Fits M w V 0 (δ^82)) :
    energy M (sample M w V δ) S ≤ 2*δ^76 := by
  apply (h.moving.propagation (by positivity : 0≤δ^76)
    p.continuous_price (fun _ => p.positive_price) p.small_price
    (fun t ht => h.step p ht e u (f t ht))).trans
  have d := h.tiny.pos
  have b := h.start (by positivity) i
  have j : 16*δ≤1 := by linarith only [d,h.tiny.small]
  linear_combination 2*b + (16*δ^77)*p.length + δ^76*j

end Test

end

/-! ## A terminal error one power smaller than the cubic drift -/

section
open Stress
variable {M : Stress.Motion} {S t s q x y a b m : ℝ} {V : ℝ → ℝ → ℝ}
variable {w : ℝ → Window} {δ u v l : ℝ}
variable {H B E : ℝ}
namespace Test
variable (h : Test M w V S δ)
include h
variable (p : Budget (M.track w) S δ)
include p

theorem accuracy (e : 0≤H) (u : δ^10*H≤1) (f : ∀ t∈Ioc 0 S, Fits M w V t H)
    (i : Fits M w V 0 (δ^82)) (z : (w S).u s=1) (a : s∈Icc 0 (M.L S)) :
    |ord M S s-trace M V S s| ≤ δ^37 := by
  have k : S∈Icc 0 S := ⟨h.watch.dur.le,le_rfl⟩
  have d := h.tiny.pos
  have j := h.energy_bound p e u (fun t b => f t (Ioo_subset_Ioc_self b)) i
  have q := h.final e (f S ⟨h.watch.dur,le_rfl⟩) (p.P_small k) z a
  have n : 0≤(M.track w).J S := (h.window k).J_nn
  have l := mul_le_mul u (p.J_bound k) (by positivity) zero_le_one
  have v : 80*δ^2 ≤ 1 := by
    linarith only [h.tiny.small,d,pow_le_of_le_one d.le h.tiny.unit (by decide : 2≠0)]
  apply (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) (by decide : 2≠0)).mp
  rw [sq_abs]
  have r := pow_le_pow_of_le_one d.le h.tiny.unit (by decide : 76≤161)
  linear_combination q + 8*j + (16*δ^161)*l + 64*r + δ^74*v

theorem positive (e : 0≤H) (u : δ^10*H≤1) (f : ∀ t∈Ioc 0 S, Fits M w V t H)
    (i : Fits M w V 0 (δ^82)) (z : (w S).u s=1) (a : s∈Icc 0 (M.L S))
    (r : δ^37 < V S (absc M S s)) : 0<ord M S s := by
  have j := (abs_le.mp (h.accuracy p e u f i z a)).1
  unfold trace at j
  linarith only [j,r]

end Test

end

/-! ## Uniform speed and slope of the comparison graph -/

section
open Stress
variable {M : Stress.Motion} {S t s q x y a b m : ℝ} {V : ℝ → ℝ → ℝ}
variable {w : ℝ → Window} {δ u v l : ℝ}
variable {p : Jet} {U : Window} {L : ℝ}
variable {A B C D H R F K r f g d j : ℝ}
variable {T : Track} {Z P : ℝ}

theorem small_speed (j : |x|≤1) (k : |y|≤1) (i : |r|≤1) (e : |v|≤1) :
    |WaveFlow.Graph.speed x y r v|≤30 := by
  have a : 1≤1+x^2 := le_add_of_nonneg_right (sq_nonneg _)
  have b (n : ℕ) : 1≤|(1+x^2)^n| :=
    (one_le_pow₀ a).trans (le_abs_self _)
  have l : |5/2-15*x^2|≤18 := by
    rw [abs_le]
    have o := pow_le_pow_left₀ (abs_nonneg _) j 2
    rw [sq_abs] at o
    constructor <;> nlinarith [sq_nonneg x]
  unfold WaveFlow.Graph.speed
  apply (abs_add_le _ _).trans
  apply (add_le_add_left (abs_add_le _ _) _).trans
  simp only [abs_div,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<10),abs_pow]
  have c (n : ℕ) : 1≤|1+x^2|^n := by rw [←abs_pow]; exact b n
  calc
    _ ≤ (1:ℝ)/1 + 10*1*1*1/1 + 18*1^3/1 := by gcongr <;> apply c
    _ ≤ _ := by norm_num

theorem line_lip {F G : ℝ → ℝ} (a : ∀ x, HasDerivAt F (G x) x) (d : ∀ x, |G x| ≤ 1) (x y : ℝ) :
    |F x-F y|≤|x-y| := by
  have z : Continuous F := continuous_iff_continuousAt.mpr fun u => (a u).continuousAt
  have f {b c : ℝ} (e : b<c) : |F c-F b|≤|c-b| := by
    obtain ⟨m,_,h⟩ := exists_hasDerivAt_eq_slope F G e z.continuousOn (fun u _ => a u)
    have k := d m
    rw [h,abs_div,div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr e.ne')),one_mul] at k
    exact k
  rcases lt_trichotomy x y with h|h|h
  · rw [abs_sub_comm,abs_sub_comm x]
    exact f h
  · simp [h]
  exact f h

end

/-! ## An elementary bound on reference motion over the comparison slab -/

section
open Stress
variable {M : Stress.Motion} {S t s q x y a b m : ℝ} {V : ℝ → ℝ → ℝ}
variable {w : ℝ → Window} {δ u v l : ℝ}
variable {H B E : ℝ}
namespace Test
variable (h : Test M w V S δ)
include h

theorem graph_jet (ht : 0≤t) (x : ℝ) {j : ℕ} (u : j∈Icc (1:ℕ) 4) :
    |spatial V j t x|≤1 :=
  (h.shallow t ht x j u).trans (pow_le_one₀ h.tiny.triple.1 h.tiny.triple.2)

theorem trace_change (p : 0<t) (x y : ℝ) :
    |V t x-V 0 y| ≤ 30*t+|x-y| := by
  have c : Continuous (fun u => V u x) := h.trial.height.comp (continuous_id.prodMk continuous_const)
  obtain ⟨a,j,k⟩ := exists_hasDerivAt_eq_slope (fun u => V u x) (fun u => speed V u x) p
    c.continuousOn (fun t b => h.trial.law t b.1 x)
  have b (i : ℕ) := h.graph_jet j.1.le x (j:=i)
  have u : |speed V a x|≤30 := small_speed (b 1 (by decide)) (b 2 (by decide))
    (b 3 (by decide)) (b 4 (by decide))
  rw [k,sub_zero,abs_div,abs_of_pos p,div_le_iff₀ p] at u
  have l := line_lip (h.trial.slope 0) (fun y => h.graph_jet le_rfl y (by decide : 1∈Icc (1:ℕ) 4)) x y
  exact (abs_sub_le _ (V 0 x) _).trans (add_le_add u l)

end Test

end

/-! ## Radial conditions involving the initial slice alone -/

section
open Stress
variable {M : Stress.Motion} {S t s q x y a b m : ℝ} {V : ℝ → ℝ → ℝ}
variable {w : ℝ → Window} {δ u v l : ℝ}
variable {H B E : ℝ}
variable {z : ℂ}

def disk (M : Stress.Motion) (δ : ℝ) (z : ℂ) := M.ball (δ^4) z

def near (M : Stress.Motion) (δ : ℝ) (z : ℂ) (t s : ℝ) :=
  δ^4*‖M.γ t s-z‖≤2

theorem disk_near (u : 3/4<((disk M δ z) t).u s) : near M δ z t s := by
  have p := radial_distance (δ^4) (M.γ t s-z)
  have k : 1/2≤radial (δ^4) (M.γ t s-z) :=
    (show (1/2:ℝ)≤3/4 by norm_num).trans u.le
  unfold near
  linarith only [p,mul_le_mul_of_nonneg_left k (by positivity : 0≤δ^4*‖M.γ t s-z‖)]

/-- Geometric data for a single observation. The graph is allowed to
depend on z. Only initial weighted integrals and initial agreement are
required from the actual motion in addition to the free flow equations. -/
structure Probe (M : Stress.Motion) (S δ : ℝ) (z : ℂ) (V : ℝ → ℝ → ℝ) : Prop where
  tiny : Tiny δ
  time : 2560000*δ*S≤1
  flow : Stress.Flow M S
  bending : (M.track (disk M δ z)).P 0≤δ^18
  length : δ^5*(M.track (disk M δ z)).J 0≤1
  graph : Trial V
  shallow : Shallow V (δ^3)
  close : ∀ s, near M δ z 0 s → gapSq M V 0 s≤δ^82

namespace Probe
variable (h : Probe M S δ z V)
include h

theorem test : Test M (disk M δ z) V S δ :=
  ⟨h.tiny,h.flow.radial_watch (pow_pos h.tiny.pos _) z,h.graph,h.shallow⟩

theorem budget : Budget (M.track (disk M δ z)) S δ :=
  ⟨h.tiny,h.time,h.test.watch.balance,h.bending,h.length⟩

theorem fits : Fits M (disk M δ z) V 0 (δ^82) :=
  fun s u => h.close s (disk_near u)

theorem contact (p : M.γ S s=z) : ∃ r, near M δ z 0 r := by
  have d := h.tiny.pos
  have a := h.flow.dur
  by_contra! f
  refine h.flow.avoid_by_bending (pow_pos d 4) z ?_ (fun r => le_of_not_ge (f r))
    ?_ ⟨a,le_rfl⟩ s p
  · have l := pow_le_of_le_one d.le h.tiny.unit (by decide : 16≠0)
    linarith only [h.time,mul_le_mul_of_nonneg_left l a.le,mul_pos d a]
  have l := pow_le_pow_of_le_one d.le h.tiny.unit (by decide : 5≤18)
  have b : 160*δ≤1 := by linarith only [d,h.tiny.small]
  change 160*(M.track (disk M δ z)).P 0 ≤ _
  linarith only [h.bending,l,mul_le_mul_of_nonneg_right b (by positivity : 0≤δ^4)]

end Probe

end

/-! ## Coarse agreement throughout the disk follows from initial contact -/

section
open Stress
variable {M : Stress.Motion} {S t s q x y a b m : ℝ} {V : ℝ → ℝ → ℝ}
variable {w : ℝ → Window} {δ u v l : ℝ}
variable {H B E : ℝ}
variable {z : ℂ}

theorem nearby {r : ℝ} (p : near M δ z 0 r) (q : near M δ z t s) :
    δ^4*|absc M t s-absc M 0 r|≤4 ∧ δ^4*|ord M t s-ord M 0 r|≤4 := by
  have i : δ^4*‖M.γ t s-M.γ 0 r‖≤4 := by
    unfold near at p q
    rw [norm_sub_rev] at p
    linarith only [p,q,mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub
      (M.γ t s) z (M.γ 0 r)) (by positivity : 0≤δ^4)]
  exact ⟨(mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm (M.γ t s-M.γ 0 r)) (by positivity)).trans i,
    (mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm (M.γ t s-M.γ 0 r)) (by positivity)).trans i⟩

namespace Probe
variable (h : Probe M S δ z V)
include h

theorem height_bound {r : ℝ} (p : near M δ z 0 r) (q : near M δ z t s)
    (a : t∈Ioc 0 S) : |ord M t s-trace M V t s| ≤ 10/δ^4 := by
  obtain ⟨i,j⟩ := nearby p q
  have d := h.tiny.pos
  have k := h.close r p
  have e : |ord M 0 r-trace M V 0 r|≤1 := by
    have u : (ord M 0 r-trace M V 0 r)^2≤1 :=
      (le_add_of_nonneg_right (sq_nonneg _)).trans (k.trans (pow_le_one₀ d.le h.tiny.unit))
    exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩
  have m : 30*δ^4*t≤1 := by
    have l := pow_le_of_le_one d.le h.tiny.unit (by decide : 4≠0)
    linarith only [mul_le_mul_of_nonneg_right l a.1.le,mul_le_mul_of_nonneg_left a.2 d.le,
      h.time,mul_pos d a.1]
  have f : |trace M V t s-trace M V 0 r|≤30*t+|absc M t s-absc M 0 r| :=
    h.test.trace_change a.1 _ _
  have b := abs_sub_le (ord M t s) (ord M 0 r) (trace M V t s)
  have c := abs_sub_le (ord M 0 r) (trace M V 0 r) (trace M V t s)
  rw [abs_sub_comm (trace M V 0 r)] at c
  rw [le_div_iff₀ (by positivity)]
  have w := pow_le_one₀ d.le h.tiny.unit (n:=4)
  linear_combination δ^4*(b+c+e+f)+i+j+m+w

end Probe

end

/-! ## A local terminal comparison from the initial slice alone -/

section
open Stress
variable {M : Stress.Motion} {S t s q x y a b m : ℝ} {V : ℝ → ℝ → ℝ}
variable {w : ℝ → Window} {δ u v l : ℝ}
variable {H B E : ℝ}
variable {z : ℂ}
namespace Probe
variable (h : Probe M S δ z V)
include h

theorem envelope (p : M.γ S s=z) :
    ∃ H, 0≤H ∧ δ^10*H≤1 ∧ ∀ t∈Ioc 0 S, Fits M (disk M δ z) V t H := by
  obtain ⟨r,i⟩ := h.contact p
  have d := h.tiny.pos
  refine ⟨(10/δ^4)^2+4,by positivity,?_,fun t k =>
    h.test.coarse (Ioc_subset_Icc_self k) (fun _ a => h.height_bound i (disk_near a) k)⟩
  have e : δ^10*((10/δ^4)^2+4)=100*δ^2+4*δ^10 := by field_simp; ring
  rw [e]
  linarith only [h.tiny.small,d,pow_le_of_le_one d.le h.tiny.unit (by decide : 2≠0),
    pow_le_of_le_one d.le h.tiny.unit (by decide : 10≠0)]

/-- No hypothesis about the flow at positive times is used other than
its geometric free flow equations and the observation of z at time S.
In particular, intermediate heights, slopes and curvatures are not inputs. -/
theorem accuracy (p : M.γ S s=z) : |z.im - V S z.re|≤δ^37 := by
  have a : S∈Icc 0 S := ⟨h.flow.dur.le,le_rfl⟩
  obtain ⟨y,b,e⟩ := (h.flow.closed S a).exists_mem_Ico (h.flow.pos S a) s 0
  rw [zero_add] at b
  have q := e.symm.trans p
  have k : (disk M δ z S).u y=1 := by
    change radial (δ^4) (M.γ S y-z)=1
    rw [q,sub_self,radial_zero]
  obtain ⟨H,n,u,f⟩ := h.envelope p
  have j := h.test.accuracy h.budget n u f h.fits k (Ico_subset_Icc_self b)
  simpa only [ord,trace,absc,q] using j

theorem rise (p : M.γ S s=z) (a : δ^37<V S z.re) : 0<z.im := by
  linarith only [(abs_le.mp (h.accuracy p)).1,a]

end Probe

end

end RelativeGraph

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.RelativeGraph.Test.step
#print axioms MigrationGeometry.Carrier.RelativeGraph.Test.energy_bound
#print axioms MigrationGeometry.Carrier.RelativeGraph.Test.accuracy
#print axioms MigrationGeometry.Carrier.RelativeGraph.Test.positive
#print axioms MigrationGeometry.Carrier.RelativeGraph.small_speed
#print axioms MigrationGeometry.Carrier.RelativeGraph.Test.trace_change
#print axioms MigrationGeometry.Carrier.RelativeGraph.Probe.contact
#print axioms MigrationGeometry.Carrier.RelativeGraph.Probe.height_bound
#print axioms MigrationGeometry.Carrier.RelativeGraph.Probe.accuracy
#print axioms MigrationGeometry.Carrier.RelativeGraph.Probe.rise

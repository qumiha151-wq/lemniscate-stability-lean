import SolitonClassification.NearMinimum.RadialDifferences

/-! # Normalized differences of the generator and radial time scales -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace NearMinimum

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {d : ℕ → ℝ}

/-- The normalizing distance is arbitrary. It need not be comparable
with the difference of the two arguments of a particular function. -/
structure Vary (d : ℕ → ℝ) (f g : ℕ → E) (x u : E) : Prop where
  left : Tendsto f atTop (𝓝 x)
  right : Tendsto g atTop (𝓝 x)
  delta : Tendsto (fun n => (d n)⁻¹ • (g n-f n)) atTop (𝓝 u)

namespace Vary
variable {f g : ℕ → E} {p q : ℕ → F} {x u : E} {y v : F}

theorem sub {φ : ℕ → ℕ} (k : Vary d f g x u) (i : Tendsto φ atTop atTop) :
    Vary (d ∘ φ) (f ∘ φ) (g ∘ φ) x u :=
  ⟨k.left.comp i,k.right.comp i,k.delta.comp i⟩

theorem fixed (d : ℕ → ℝ) (a : Tendsto f atTop (𝓝 x)) : Vary d f f x 0 :=
  ⟨a,a,by simp⟩

theorem constant (d : ℕ → ℝ) (x : E) : Vary d (fun _ => x) (fun _ => x) x 0 :=
  fixed d tendsto_const_nhds

theorem pair (a : Vary d f g x u) (b : Vary d p q y v) :
    Vary d (fun n => (f n,p n)) (fun n => (g n,q n)) (x,y) (u,v) :=
  ⟨a.left.prodMk_nhds b.left,a.right.prodMk_nhds b.right,a.delta.prodMk_nhds b.delta⟩

theorem along {H : E → F} {L : E →L[ℝ] F} (a : Vary d f g x u)
    (h : HasStrictFDerivAt H L x) :
    Vary d (fun n => H (f n)) (fun n => H (g n)) (H x) (L u) := by
  refine ⟨h.continuousAt.tendsto.comp a.left,h.continuousAt.tendsto.comp a.right,?_⟩
  have k := h.isLittleO.comp_tendsto (a.right.prodMk_nhds a.left)
  have l := ((Asymptotics.isBigO_refl (fun n => (d n)⁻¹) atTop).smul_isLittleO k).norm_right
  have s := l.tendsto_zero_of_tendsto a.delta.norm
  have t := s.add ((L.continuous.tendsto _).comp a.delta)
  simpa only [Function.comp_def,zero_add,map_smul,map_sub,smul_sub,sub_add_cancel] using t

end Vary

end

/-! ## Arithmetic and real powers for normalized differences -/

section
namespace Vary
variable {d f g p q : ℕ → ℝ} {x y u v : ℝ}

theorem real (a : Vary d f g x u) : Tendsto (fun n => (g n-f n)/d n) atTop (𝓝 u) :=
  a.delta.congr fun _ => by rw [smul_eq_mul,div_eq_inv_mul]

theorem of_real (l : Tendsto f atTop (𝓝 x)) (r : Tendsto g atTop (𝓝 x))
    (j : Tendsto (fun n => (g n-f n)/d n) atTop (𝓝 u)) : Vary d f g x u :=
  ⟨l,r,j.congr fun _ => by rw [smul_eq_mul,div_eq_inv_mul]⟩

theorem add (a : Vary d f g x u) (b : Vary d p q y v) :
    Vary d (fun n => f n+p n) (fun n => g n+q n) (x+y) (u+v) :=
  of_real (a.left.add b.left) (a.right.add b.right)
    ((a.real.add b.real).congr fun _ => by ring)

theorem minus (a : Vary d f g x u) (b : Vary d p q y v) :
    Vary d (fun n => f n-p n) (fun n => g n-q n) (x-y) (u-v) :=
  of_real (a.left.sub b.left) (a.right.sub b.right)
    ((a.real.sub b.real).congr fun _ => by ring)

theorem mul (a : Vary d f g x u) (b : Vary d p q y v) :
    Vary d (fun n => f n*p n) (fun n => g n*q n) (x*y) (u*y+x*v) :=
  of_real (a.left.mul b.left) (a.right.mul b.right)
    (((a.real.mul b.right).add (a.left.mul b.real)).congr fun _ => by ring)

theorem apply_real {H : ℝ → ℝ} (a : Vary d f g x u) (h : HasStrictDerivAt H y x) :
    Vary d (fun n => H (f n)) (fun n => H (g n)) (H x) (u*y) :=
  a.along h.hasStrictFDerivAt

theorem rpow (a : Vary d f g x u) (b : x≠0) (r : ℝ) :
    Vary d (fun n => f n^r) (fun n => g n^r) (x^r) (u*(r*x^(r-1))) :=
  a.apply_real (Real.hasStrictDerivAt_rpow_const (Or.inl b))

theorem inv (a : Vary d f g x u) (h : x≠0) :
    Vary d (fun n => (f n)⁻¹) (fun n => (g n)⁻¹) x⁻¹ (u*(-(x^2)⁻¹)) :=
  a.apply_real (hasStrictDerivAt_inv h)

theorem quotient (a : Vary d f g x u) (i : x≠0) :
    Tendsto (fun n => (g n/f n-1)/d n) atTop (𝓝 (u/x)) := by
  apply (a.real.div a.left i).congr'
  filter_upwards [a.left.eventually_ne i] with n k
  rw [Pi.div_apply,div_right_comm,sub_div,div_self k]

end Vary

end

/-! ## Compare radial lengths using a single growing reference scale -/

section
namespace Vary
variable {d f g p q : ℕ → ℝ} {x y u v : ℝ}

theorem congr (a : Vary d f g x u) (l : f =ᶠ[atTop] p) (r : g =ᶠ[atTop] q) :
    Vary d p q x u := by
  refine of_real (a.left.congr' l) (a.right.congr' r) (a.real.congr' ?_)
  filter_upwards [l,r] with n h k
  rw [←h,←k]

end Vary

namespace Passage
namespace Compare
variable {d r s R : ℕ → ℝ} {u x y B K : ℝ}

structure Radii (d r s R : ℕ → ℝ) (u : ℝ) : Prop where
  far : Tendsto R atTop atTop
  ratio : Vary d (fun n => r n/R n) (fun n => s n/R n) 1 u

theorem top (a : Tendsto R atTop atTop) (b : Tendsto (fun n => r n/R n) atTop (𝓝 1)) :
    Tendsto r atTop atTop := by
  apply (b.pos_mul_atTop one_pos a).congr'
  filter_upwards [a.eventually (eventually_gt_atTop 0)] with n g
  exact div_mul_cancel₀ _ g.ne'

namespace Radii
variable (a : Radii d r s R u)
include a

theorem left : Tendsto r atTop atTop := top a.far a.ratio.left
theorem right : Tendsto s atTop atTop := top a.far a.ratio.right

theorem shifted : Vary d (fun n => (1+r n)/R n) (fun n => (1+s n)/R n) 1 u := by
  have k := (Vary.fixed d (a.far.const_div_atTop 1)).add a.ratio
  rw [zero_add,zero_add] at k
  exact k.congr (Eventually.of_forall fun _ => (add_div _ _ _).symm)
    (Eventually.of_forall fun _ => (add_div _ _ _).symm)

theorem power (p : ℝ) :
    Vary d (fun n => (1+r n)^p/R n^p) (fun n => (1+s n)^p/R n^p) 1 (u*p) := by
  have k := a.shifted.rpow one_ne_zero p
  rw [Real.one_rpow,Real.one_rpow,mul_one] at k
  refine k.congr ?_ ?_
  · filter_upwards [a.far.eventually (eventually_ge_atTop 0),a.left.eventually
      (eventually_ge_atTop 0)] with n y x
    exact Real.div_rpow (by positivity) y _
  filter_upwards [a.far.eventually (eventually_ge_atTop 0),a.right.eventually
    (eventually_ge_atTop 0)] with n y x
  exact Real.div_rpow (by positivity) y _

end Radii
end Compare
end Passage

end

/-! ## The normalized relative time difference and the relative radial scale -/

section
namespace Passage
namespace Compare
variable {d r s R : ℕ → ℝ} {u x y B K : ℝ}

namespace Radii
variable (a : Radii d r s R u)
include a

theorem scaled_time :
    Vary d (fun n => time (r n)/R n^((4:ℝ)/3)) (fun n => time (s n)/R n^((4:ℝ)/3))
      (3/4) u := by
  have h := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<4/3)).comp a.far
  have m := (Vary.constant d ((3:ℝ)/4)).mul
    ((a.power (4/3)).minus (Vary.fixed d (h.const_div_atTop 1)))
  simp only [sub_zero,mul_one,zero_add,Function.comp_def] at m
  rw [show 3/4*(u*(4/3))=u by ring] at m
  exact m.congr (Eventually.of_forall fun _ => by unfold time;ring)
    (Eventually.of_forall fun _ => by unfold time;ring)

theorem stretch :
    Vary d (fun _ => (1:ℝ)) (fun n => time (s n)/time (r n)) 1 (4*u/3) := by
  have b := a.scaled_time
  have k := b.right.div b.left (by norm_num)
  have g := b.quotient (by norm_num)
  rw [div_self (by norm_num : (3/4:ℝ)≠0)] at k
  rw [show u/(3/4)=4*u/3 by ring] at g
  apply Vary.of_real tendsto_const_nhds
  · apply k.congr'
    filter_upwards [a.far.eventually (eventually_gt_atTop 0)] with n m
    exact div_div_div_cancel_right₀ (Real.rpow_pos_of_pos m _).ne' _ _
  apply g.congr'
  filter_upwards [a.far.eventually (eventually_gt_atTop 0)] with n m
  rw [div_div_div_cancel_right₀ (Real.rpow_pos_of_pos m _).ne']

theorem speed_limit :
    Tendsto (fun n => speed (time (s n)/time (r n)) (d n)) atTop (𝓝 (4*u/3)) :=
  a.stretch.real

theorem spin_ratio :
    Vary d (fun n => scale (time (r n))^2/R n^((2:ℝ)/3))
      (fun n => scale (time (s n))^2/R n^((2:ℝ)/3)) 1 (2*u/3) := by
  have g := a.power (2/3)
  rw [show u*(2/3)=2*u/3 by ring] at g
  have m (x : ℝ) (i : 0≤x) : (1+x)^((2:ℝ)/3)=scale (time x)^2 := by
    rw [scale_time i,←Real.rpow_mul_natCast (by positivity : 0≤1+x)]
    norm_num
  refine g.congr ?_ ?_
  · filter_upwards [a.left.eventually (eventually_ge_atTop 0)] with n h
    rw [m _ h]
  filter_upwards [a.right.eventually (eventually_ge_atTop 0)] with n h
  rw [m _ h]

end Radii
end Compare
end Passage

end

/-! ## Secants of the generator coefficients at the label scale -/

section
namespace Passage
namespace Compare
variable {d r s R : ℕ → ℝ} {u x y B K : ℝ}

variable {a b c e : ℕ → ℝ}

def respeed (R b : ℕ → ℝ) (n : ℕ) := b n*R n^((2:ℝ)/3)

structure Speeds (d a b c e R : ℕ → ℝ) (B K : ℝ) : Prop where
  far : Tendsto R atTop atTop
  first : Tendsto a atTop (𝓝 1)
  second : Tendsto c atTop (𝓝 1)
  unit : ∀ᶠ n in atTop, a n^2+b n^2=1 ∧ c n^2+e n^2=1
  scaled : Vary d (respeed R b) (respeed R e) B K

namespace Speeds
variable (w : Speeds d a b c e R B K)
include w

theorem spin : Vary d b e 0 0 := by
  have m := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<2/3)).comp w.far
  have j := w.scaled.mul (Vary.fixed d m.inv_tendsto_atTop)
  simp only [mul_zero,add_zero] at j
  refine j.congr ?_ ?_ <;>
    filter_upwards [w.far.eventually (eventually_gt_atTop 0)] with n h <;>
    simp only [respeed,Pi.inv_apply,Function.comp_apply,mul_assoc,
      mul_inv_cancel₀ (Real.rpow_pos_of_pos h _).ne',mul_one]

theorem speed : Vary d a c 1 0 := by
  have m := w.spin
  have h := w.second.add w.first
  have p : (1:ℝ)+1≠0 := by norm_num
  have q := (m.real.mul (m.right.add m.left)).neg.div h p
  rw [zero_mul,neg_zero,zero_div] at q
  apply Vary.of_real w.first w.second
  apply q.congr'
  filter_upwards [w.unit,h.eventually_ne p] with n j i
  change c n+a n≠0 at i
  simp only [Pi.div_apply]
  rw [div_eq_iff i]
  linear_combination (1/d n)*j.1 - (1/d n)*j.2

theorem at_scale (l : Radii d r s R u) :
    Vary d (fun n => b n*scale (time (r n))^2)
      (fun n => e n*scale (time (s n))^2) B (K+B*(2*u/3)) := by
  have g := w.scaled.mul l.spin_ratio
  rw [mul_one,mul_one] at g
  refine g.congr ?_ ?_ <;>
    filter_upwards [w.far.eventually (eventually_gt_atTop 0)] with n h <;>
    unfold respeed <;> have := Real.rpow_pos_of_pos h ((2:ℝ)/3) <;> field_simp

end Speeds
end Compare
end Passage

end

end NearMinimum

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.NearMinimum.Vary.along
#print axioms ClosedSimilarity.Limits.NearMinimum.Vary.pair
#print axioms ClosedSimilarity.Limits.NearMinimum.Vary.rpow
#print axioms ClosedSimilarity.Limits.NearMinimum.Vary.quotient
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Compare.Radii.power
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Compare.Radii.speed_limit
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Compare.Radii.spin_ratio
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Compare.Speeds.speed
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Compare.Speeds.at_scale

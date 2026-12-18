import SolitonClassification.Third.Comparison
import SolitonClassification.Moduli.Theorem
import SolitonClassification.ArcConclusion

/-! # The normalized signatures of all oriented circle covers -/

noncomputable section
open Set Filter Real
open scoped ContDiff Topology ComplexConjugate
namespace ClosedSimilarity.Extensions

open ClosedSimilarity.ShapeMoments ClosedSimilarity.ShapeMoments.Shooting
open ClosedSimilarity.ShapeMoments.Images
open ClosedSimilarity.Preparation ClosedSimilarity.Families
open Marked
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

/-- Compute the code directly on a possibly unnormalized curve.
The selected point may be away from the origin of arclength. -/
def readAt (m : Marked) (s d : ℝ) : Signature :=
  ![d*m.curve.period,m.rot/d^4,m.curve.k s/d,m.along s/d^3,m.across s/d^3]

theorem read_shift (m : Marked) (s : ℝ) {d : ℝ} (hd : 0<d) :
    (m.shift s hd).signature=readAt m s d := by
  change ![d*m.curve.period,m.rot/d^4,m.curve.k (old s d 0)/d,
    m.along s/d^3,m.across s/d^3]=_
  rw [zero_old]
  rfl

theorem code_at {m : Marked} {s d : ℝ} (hd : 0<d) (r : d^4=m.dil)
    (t : m.TopAt s) (u : m.Reduced) :
    Canonical (readAt m s d) ∧ Describes (readAt m s d) m.curve := by
  have a := standard_shift hd r t u
  rw [← read_shift m s hd]
  refine ⟨(canonical_iff a.toAnchored).mpr a, -s*d,d⁻¹,inv_pos.mpr hd,?_,?_⟩
  · change m.curve.period=d⁻¹*(d*m.curve.period)
    rw [inv_mul_cancel_left₀ hd.ne']
  · intro x
    rw [from_anchor a.toAnchored]
    change m.curve.k x=m.curve.k (old s d (-s*d+x/d⁻¹))/d/d⁻¹
    have w : old s d (-s*d+x/d⁻¹)=x := by
      rw [old,div_inv_eq_mul]
      field_simp
      ring
    rw [w,div_inv_eq_mul,div_mul_cancel₀ _ hd.ne']

/-- Keep the signed curvature after the traversal length is dropped. -/
def circleKey (K : ℝ) : Quad := ![0,K,0,-(K^3/2)]

def circleCode (K : ℝ) (n : ℕ) : Signature :=
  Shooting.attach (circleKey K) (2*π*n/|K|)

def roundSeed : Marked :=
  ⟨Minimum.unitCircle,1/2,0,0,0,Minimum.circle_law 0⟩

theorem circle_along (s : ℝ) : roundSeed.along s=0 := by
  simp only [roundSeed,along,ax,ay,Minimum.unitCircle]
  ring

theorem circle_across (s : ℝ) : roundSeed.across s= -(1/2) := by
  simp only [roundSeed,Marked.across,ax,ay,Minimum.unitCircle]
  linarith only [sin_sq_add_cos_sq s]

theorem circle_top (i : Direction) : (signed i roundSeed).TopAt 0 := by
  intro t
  rw [signed_along,signed_along,signed_across,signed_across,circle_along,circle_along,
    circle_across,circle_across]
  exact ⟨le_rfl,fun _ => ⟨le_rfl,fun _ => le_rfl⟩⟩

theorem choose_circle (K : ℝ) : ∃ i : Direction,hand i*way i*|K|=K := by
  rcases le_total 0 K with l|l
  · exact ⟨(false,true),by simp [hand,way,Shooting.sign,abs_of_nonneg l]⟩
  · exact ⟨(true,true),by simp [hand,way,Shooting.sign,abs_of_nonpos l]⟩

variable {K : ℝ}

theorem circle_once (h : K^4=2) : Canonical (Shooting.attach (circleKey K) (2*π/|K|)) := by
  have k : 0 < |K| := abs_pos.mpr (by rintro rfl;norm_num at h)
  obtain ⟨i,e⟩ := choose_circle K
  have a : (|K|⁻¹)^4=(signed i roundSeed).dil := by
    change _=(1:ℝ)/2
    rw [inv_pow,← abs_pow,h]
    norm_num
  have g := (code_at (inv_pos.mpr k) a (circle_top i) (signed_reduced i _ fun _ => rfl)).1
  have identity : readAt (signed i roundSeed) 0 |K|⁻¹ =
      Shooting.attach (circleKey K) (2*π/|K|) := by
    rw [readAt,signed_along,signed_across,circle_along,circle_across]
    change ![|K|⁻¹*(2*π),hand i*0/(|K|⁻¹)^4,hand i*(way i*1)/|K|⁻¹,
      way i*0/(|K|⁻¹)^3,hand i*(way i* -(1/2))/(|K|⁻¹)^3]=
        ![2*π/|K|,0,K,0,-(K^3/2)]
    have d : hand i*(way i* -(1/2))/(|K|⁻¹)^3 = -(K^3/2) := by
      have l : hand i*way i*|K|^3=K^3 := by
        calc
          _ = (hand i*way i*|K|)^3 := by
            rw [mul_pow,mul_pow,show hand i^3=hand i by rw [pow_succ,hand_sq,one_mul],
              show way i^3=way i by rw [pow_succ,way_sq,one_mul]]
          _ = _ := by rw [e]
      rw [inv_pow,div_inv_eq_mul,←l]
      ring
    rw [d,inv_mul_eq_div,mul_zero,zero_div,mul_one,div_inv_eq_mul,e,mul_zero,zero_div]
  rwa [identity] at g

theorem circle_total (h : K^4=2) {L : ℝ}
    (d : Canonical (Shooting.attach (circleKey K) L)) :
    total (Shooting.attach (circleKey K) L)=L*K := by
  let p := Shooting.attach (circleKey K) L
  have e : equilibrium p := ⟨rfl,(mul_zero K).symm,h⟩
  have con : ∀ t,route p t .k=p 2 := by
    obtain ⟨m,a,u⟩ := realizes (p:=p) d.1 d.2.1
    rw [←u] at e ⊢
    rw [from_anchor a]
    exact (equilibrium_iff a).mp e
  change (∫ t in (0:ℝ)..L,route p t .k)=_
  simp only [con,intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  rfl

theorem circle_primitive (h : K^4=2) : Primitive (circleKey K) (2*π/|K|) := by
  refine ⟨circle_once h,?_⟩
  intro L d
  change Canonical (Shooting.attach (circleKey K) L) at d
  have lp : 0<L := d.1
  have k : K≠0 := by rintro rfl;norm_num at h
  obtain ⟨m,e⟩ := total_integer d
  rw [circle_total h d] at e
  have u : m≠0 := by
    intro a
    rw [a,Int.cast_zero,zero_mul] at e
    exact mul_ne_zero lp.ne' k e
  have z : (1:ℝ) ≤ |(m:ℝ)| := by exact_mod_cast Int.one_le_abs u
  have f := congrArg abs e
  rw [abs_mul,abs_mul,abs_of_pos lp,abs_of_pos (show (0:ℝ)<2*π by positivity)] at f
  apply (div_le_iff₀ (abs_pos.mpr k)).mpr
  rw [f]
  exact le_mul_of_one_le_left (by positivity) z

theorem circle_all_lengths (h : K^4=2) (L : ℝ) :
    Canonical (Shooting.attach (circleKey K) L) ↔
      ∃! n : ℕ, 0<n ∧ L=2*π*n/|K| := by
  rw [unique_cover (circle_primitive h)]
  have eq (n : ℕ) : n*(2*π/|K|)=2*π*n/|K| := by ring
  simp only [eq]

theorem circle_legal (h : K^4=2) {n : ℕ} (j : 0<n) : Canonical (circleCode K n) :=
  (all_covers (circle_primitive h) _).mpr ⟨n,j,by ring⟩

theorem circle_directed (h : K^4=2) {n : ℕ} (j : 0<n) :
    Canonical (circleCode K n) ∧ Shooting.cut (circleCode K n)=circleKey K ∧
    Primitive (circleKey K) (2*π/|K|) ∧ circleKey K ≠ circleKey (-K) := by
  refine ⟨circle_legal h j,cut_attach _ _,circle_primitive h,?_⟩
  intro e
  have s : K= -K := congrFun e 1
  have z : K=0 := by linarith only [s]
  rw [z] at h
  norm_num at h

/-- An equilibrium of the finite test is a circle with integer multiplicity. -/
theorem all_equilibria (p : Signature) :
    Canonical p ∧ equilibrium p ↔
      p 2^4=2 ∧ ∃! n : ℕ,0<n ∧ p=circleCode (p 2) n := by
  constructor
  · rintro ⟨d,e⟩
    have h := e.2.2
    have nz : p 2≠0 := by intro z;rw [z] at h;norm_num at h
    have a := d.2.2.1 e
    have b := (mul_eq_zero.mp (e.2.1.symm.trans a)).resolve_left nz
    have v : Shooting.cut p=circleKey (p 2) := by
      rw [Shooting.cut,circleKey,a,b,e.1]
    have g : Canonical (Shooting.attach (circleKey (p 2)) (p 0)) := by
      rwa [←v,attach_cut]
    obtain ⟨n,⟨j,l⟩,f⟩ := (circle_all_lengths h _).mp g
    refine ⟨h,n,⟨j,?_⟩,fun m u => f m ⟨u.1,congrFun u.2 0⟩⟩
    rw [circleCode,←l,←v,attach_cut]
  · rintro ⟨h,n,⟨j,e⟩,_⟩
    have c := circle_legal h j
    have k : equilibrium (circleCode (p 2) n) := ⟨rfl,(mul_zero _).symm,h⟩
    exact e.symm ▸ (And.intro c k)

theorem circle_option (h : K^4=2) {n : ℕ} (j : 0<n) (i : Direction) {q : Quad} :
    Winner (circleCode K n) (score i (circleCode K n)) q ↔
      q= circleKey (hand i*(way i*K)) := by
  have d := circle_legal h j
  have e : equilibrium (circleCode K n) := ⟨rfl,(mul_zero _).symm,h⟩
  have s : score i (circleCode K n) 0=circleKey (hand i*(way i*K)) := by
    obtain ⟨m,a,r⟩ := ((Shooting.classification _).mp d).exists
    have g := score_expr i a.toAnchored 0
    rw [a.toAnchored.drift.1,a.toAnchored.drift.2] at g
    have r1 : m.rot=0 := congrFun r 1
    have r2 : m.curve.k 0=K := congrFun r 2
    have r3 : m.vx=0 := congrFun r 3
    have r4 : m.vy= -(K^3/2) := congrFun r 4
    rw [r,r1,r2,r3,r4] at g
    rw [g,circleKey,mul_zero,mul_zero,mul_pow,mul_pow,
      show hand i^3=hand i by rw [pow_succ,hand_sq,one_mul],
      show way i^3=way i by rw [pow_succ,way_sq,one_mul]]
    rw [show hand i*(way i* -(K^3/2))= -(hand i*(way i*K^3)/2) by ring]
  have v (w : Quad) (b : Winner (circleCode K n) (score i (circleCode K n)) w) :
      w=circleKey (hand i*(way i*K)) := by
    obtain ⟨t,h,rfl⟩ := b.1
    rwa [h.2 e]
  refine ⟨v _,fun b => ?_⟩
  obtain ⟨x,f,_⟩ := one_winner d i
  rwa [b,←v _ f]

theorem circle_options (h : K^4=2) {n : ℕ} (j : 0<n) :
    options (circleCode K n)={circleKey K,circleKey (-K)} := by
  ext q
  change (∃ i,Winner _ (score i (circleCode K n)) q) ↔ q=circleKey K ∨ q=circleKey (-K)
  simp_rw [circle_option h j]
  constructor
  · rintro ⟨⟨a,b⟩,rfl⟩
    cases a <;> cases b <;> simp [hand,way,Shooting.sign]
  · rintro (rfl|rfl)
    · exact ⟨(false,true),by simp [hand,way,Shooting.sign]⟩
    · exact ⟨(true,true),by simp [hand,way,Shooting.sign]⟩

theorem key_le {x y : ℝ} (a : x≤y) : toLex (circleKey x) ≤ toLex (circleKey y) := by
  rcases a.eq_or_lt with rfl|k
  · exact le_rfl
  · apply le_of_lt
    refine ⟨1,?_,k⟩
    intro i w
    rw [(Fin.lt_one_iff i).mp w]
    rfl

theorem circle_image (h : K^4=2) {n : ℕ} (j : 0<n) :
    minimum (circleCode K n) (circleKey (-|K|)) ∧
      ImageCode (circleKey (-|K|)) (picture (circleKey K)) := by
  have v : minimum (circleCode K n) (circleKey (-|K|)) := by
    rw [minimum,circle_options h j]
    constructor
    · rcases le_total 0 K with l|l
      · rw [abs_of_nonneg l];exact mem_insert_of_mem _ (mem_singleton _)
      · rw [abs_of_nonpos l,neg_neg];exact mem_insert _ _
    · intro q d
      rcases (show q=circleKey K ∨ q=circleKey (-K) from d) with rfl|rfl
      · exact key_le (neg_abs_le K)
      · exact key_le (neg_le_neg (le_abs_self K))
  refine ⟨v,?_⟩
  have x := (minimum_iff (circle_legal h j)).mp v
  rwa [circleCode,cut_attach] at x

end ClosedSimilarity.Extensions

#print axioms ClosedSimilarity.Extensions.code_at
#print axioms ClosedSimilarity.Extensions.circle_once
#print axioms ClosedSimilarity.Extensions.circle_primitive
#print axioms ClosedSimilarity.Extensions.circle_all_lengths
#print axioms ClosedSimilarity.Extensions.circle_directed
#print axioms ClosedSimilarity.Extensions.all_equilibria
#print axioms ClosedSimilarity.Extensions.circle_options
#print axioms ClosedSimilarity.Extensions.circle_image

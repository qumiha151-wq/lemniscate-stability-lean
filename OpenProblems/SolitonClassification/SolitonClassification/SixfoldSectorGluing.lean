import SolitonClassification.JellyfishWedgeSigns

noncomputable section
open Set Complex
open scoped ComplexConjugate
namespace ClosedSimilarity.SixfoldSector

def phase (a : ℝ) : ℂ := Complex.exp ((a:ℂ)*Complex.I)

theorem phase_add (a b : ℝ) : phase (a+b)=phase a*phase b := by
  simp only [phase,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem phase_conj (a : ℝ) : conj (phase a)=phase (-a) := by
  simp [phase,←Complex.exp_conj]

private def direction (z : ℂ) := toIcoMod Real.two_pi_pos 0 z.arg

private theorem direction_polar {r a : ℝ} (hr : 0<r) (ha : a∈Ico 0 (2*Real.pi)) :
    direction ((r:ℂ)*phase a)=a := by
  rw [direction,Complex.arg_real_mul _ hr,phase,Complex.arg_exp_mul_I,toIocMod,toIcoMod_sub_zsmul]
  exact (toIcoMod_eq_iff _).mpr ⟨by simpa using ha,0,by simp⟩

private def δ := Real.pi/6

private theorem dp : 0<δ := by unfold δ;positivity

/-- Reflection at the marked seam and a genuine two-half-arc rotation imply
injectivity on the half-open full period from one sector-controlled half arc. -/
theorem twelve_arcs {z : ℝ → ℂ}
    (reflect : ∀s,z (-s)=conj (z s))
    (shift : ∀s,z (s+2)=phase (2*(Real.pi/6))*z s)
    (first : ∃r : ℝ, 0<r ∧ z 0=(r:ℂ)*phase 0)
    (last : ∃r : ℝ, 0<r ∧ z 1=(r:ℂ)*phase (Real.pi/6))
    (interior : ∀s∈Ioo (0:ℝ) 1, 0<(z s).im ∧
      0<Real.sin (Real.pi/6)*(z s).re-Real.cos (Real.pi/6)*(z s).im)
    (inj : InjOn z (Icc 0 1)) : InjOn z (Ico 0 12) := by
  have polar {s : ℝ} (hs : s∈Ioo (0:ℝ) 1) :
      ∃ r a : ℝ,0<r ∧ a∈Ioo 0 δ ∧ z s=(r:ℂ)*phase a := by
    obtain ⟨h,j⟩:=interior s hs
    have nz : z s≠0 := fun eq => by simp [eq] at h
    exact ⟨‖z s‖,(z s).arg,norm_pos_iff.mpr nz,
      JellyfishSector.arg_between_seams dp h j,(Complex.norm_mul_exp_arg_mul_I _).symm⟩
  have flip (s : ℝ) : z s=phase (2*δ)*conj (z (2-s)) := by
    convert shift (-(2-s)) using 1
    · congr 1;ring
    · rw [reflect];rfl
  have pairPolar {s : ℝ} (hs : s∈Ico (0:ℝ) 2) :
      ∃ r a : ℝ, 0<r ∧ a∈Ico 0 (2*δ) ∧
        (s≤1 → a≤δ) ∧ (1<s → δ<a) ∧ z s=(r:ℂ)*phase a := by
    rcases eq_or_lt_of_le hs.1 with es|ls
    · subst s
      obtain ⟨r,hr,e⟩:=first
      exact ⟨r,0,hr,⟨le_rfl,by linarith [dp]⟩,fun _ => dp.le,by intro h;linarith,e⟩
    rcases lt_trichotomy s 1 with lt|eq|gt
    · obtain ⟨r,a,h,ha,e⟩:=polar ⟨ls,lt⟩
      exact ⟨r,a,h,⟨ha.1.le,by linarith [ha.2,dp]⟩,fun _=>ha.2.le,by intro h;linarith,e⟩
    · subst s
      obtain ⟨r,hr,e⟩:=last
      exact ⟨r,δ,hr,⟨dp.le,by linarith [dp]⟩,fun _=>le_rfl,by intro h;linarith,e⟩
    · obtain ⟨r,a,hr,ha,e⟩:=polar (s:=2-s) ⟨by linarith [hs.2],by linarith⟩
      refine ⟨r,2*δ-a,hr,⟨by linarith [ha.2,dp],by linarith [ha.1]⟩,by intro h;linarith,
        fun _=>by linarith [ha.2],?_⟩
      rw [flip s,e,map_mul,Complex.conj_ofReal,phase_conj,sub_eq_add_neg,phase_add]
      ring
  have angle {a r : ℝ} (hr : 0<r) (ha : a∈Ico 0 (2*δ)) :
      direction ((r:ℂ)*phase a)=a :=
    direction_polar hr ⟨ha.1,by dsimp [δ] at ha;linarith [ha.2,Real.pi_pos]⟩
  have pairInj : InjOn z (Ico 0 2) := by
    intro s hs t ht eq
    obtain ⟨r,a,hr,ha,as₁,as₂,es⟩:=pairPolar hs
    obtain ⟨q,b,hq,hb,bt₁,bt₂,et⟩:=pairPolar ht
    have eqab := congrArg direction eq
    rw [es,et,angle hr ha,angle hq hb] at eqab
    rcases le_or_gt s 1 with ls|gs
    · rcases le_or_gt t 1 with lt|gt
      · exact inj ⟨hs.1,ls⟩ ⟨ht.1,lt⟩ eq
      · linarith [as₁ ls,bt₂ gt]
    · rcases le_or_gt t 1 with lt|gt
      · linarith [as₂ gs,bt₁ lt]
      · rw [flip s,flip t] at eq
        have e := (mul_right_inj' (Complex.exp_ne_zero _)).mp eq
        have f := inj (x₁:=2-s) (x₂:=2-t) ⟨by linarith [hs.2],by linarith⟩
          ⟨by linarith [ht.2],by linarith⟩ (by simpa using congrArg (starRingEnd ℂ) e)
        linarith
  have steps (i : ℕ) (s : ℝ) : z (2*(i:ℝ)+s)=phase (2*(i:ℝ)*δ)*z s := by
    induction i with
    | zero => simp [phase]
    | succ i ih =>
      rw [Nat.cast_succ,show 2*((i:ℝ)+1)+s=(2*i+s)+2 by ring,shift,ih,
        show 2*((i:ℝ)+1)*δ=2*δ+2*i*δ by ring,phase_add]
      simp only [δ,mul_assoc]
  have split {t : ℝ} (ht : t∈Ico 0 12) :
      ∃i:ℕ, i<6 ∧ ∃s∈Ico (0:ℝ) 2,t=2*i+s := by
    let i:=⌊t/2⌋₊
    have l : (i:ℝ)≤t/2 := Nat.floor_le (by linarith [ht.1])
    have h : t/2<(i:ℝ)+1 := Nat.lt_floor_add_one _
    have n : (i:ℝ)<6 := by linarith [ht.2]
    exact ⟨i,by exact_mod_cast n,t-2*i,⟨by linarith,by linarith⟩,by ring⟩
  have mark {i : ℕ} (hi : i<6) {s : ℝ} (hs : s∈Ico 0 2) :
      direction (z (2*(i:ℝ)+s))∈Ico (2*i*δ) (2*((i:ℝ)+1)*δ) := by
    obtain ⟨r,a,hr,ha,_,_,e⟩:=pairPolar hs
    have n : (i:ℝ)≤5 := by exact_mod_cast (show i≤5 by omega)
    have l : 0≤2*(i:ℝ)*δ := by have:=dp;positivity
    have hbound : 2*(i:ℝ)*δ+2*δ≤2*Real.pi := by
      dsimp [δ]
      nlinarith [mul_nonneg (sub_nonneg.mpr n) Real.pi_pos.le]
    rw [steps,e,show phase (2*(i:ℝ)*δ)*((r:ℂ)*phase a)=(r:ℂ)*phase (2*i*δ+a) by
      rw [phase_add];ring,direction_polar hr ⟨by linarith [ha.1],by linarith [ha.2]⟩]
    constructor <;> linarith [ha.1,ha.2]
  intro t ht w hw eq
  obtain ⟨i,hi,s,hs,rfl⟩:=split ht
  obtain ⟨j,hj,v,hv,rfl⟩:=split hw
  have a:=mark hi hs
  have b:=mark hj hv
  rw [eq] at a
  have same : i=j := by
    rcases lt_trichotomy i j with lt|e|gt
    · have h : (i:ℝ)+1 ≤ (j:ℝ) := by exact_mod_cast lt
      nlinarith [mul_nonneg (sub_nonneg.mpr h) dp.le,a.2,b.1]
    · exact e
    · have h : (j:ℝ)+1 ≤ (i:ℝ) := by exact_mod_cast gt
      nlinarith [mul_nonneg (sub_nonneg.mpr h) dp.le,b.2,a.1]
  subst j
  rw [steps,steps] at eq
  rw [pairInj hs hv ((mul_right_inj' (Complex.exp_ne_zero _)).mp eq)]

end ClosedSimilarity.SixfoldSector
#print axioms ClosedSimilarity.SixfoldSector.twelve_arcs

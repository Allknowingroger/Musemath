import OMAStatements.S_mo_444956
import Mathlib

open OMA.S_mo_444956

/-- The frame at an endpoint: the identity at `false`, and the chosen
zero-winding arrow `false → true` at `true`. -/
private def frame {G : Type*} [Group G] (b : G) : Bool → G
  | false => 1
  | true => b

/-- Normal form for a marked map: every arrow is determined by the
winding-one loop at `false` and the zero-winding arrow `false → true`. -/
private theorem normalForm {G : Type*} [Group G] (F : MarkedMap G)
    (i j : Bool) (n : ℤ) :
    F.mon i j n =
      (frame (F.mon false true 0) i)⁻¹ * F.mon false false 1 ^ n *
        frame (F.mon false true 0) j := by
  have hpow : ∀ n : ℤ, F.mon false false n = F.mon false false 1 ^ n := by
    intro n
    let f : Multiplicative ℤ →* G :=
      { toFun := fun x => F.mon false false x.toAdd
        map_one' := F.id_mon false
        map_mul' := fun x y =>
          F.comp_mon false false false x.toAdd y.toAdd }
    simpa [f] using f.map_zpow (Multiplicative.ofAdd (1 : ℤ)) n
  have hframe : ∀ t : Bool,
      F.mon false t 0 = frame (F.mon false true 0) t := by
    intro t
    cases t <;> simp [frame, F.id_mon]
  have h₁ := F.comp_mon false i j 0 n
  have h₂ := F.comp_mon false false j n 0
  rw [zero_add, hframe i] at h₁
  rw [add_zero, hpow n, hframe j] at h₂
  calc F.mon i j n
      = (frame (F.mon false true 0) i)⁻¹ *
          (frame (F.mon false true 0) i * F.mon i j n) := by simp
    _ = (frame (F.mon false true 0) i)⁻¹ * F.mon false false 1 ^ n *
          frame (F.mon false true 0) j := by
        rw [← h₁, h₂, mul_assoc]

theorem OMA.solution : type_of% @OMA.S_mo_444956.main := by
  intro G _ _
  constructor
  · constructor
    · intro F H h
      have ha : F.mon false false 1 = H.mon false false 1 :=
        congrArg Prod.fst h
      have hb : F.mon false true 0 = H.mon false true 0 :=
        congrArg Prod.snd h
      have hm : F.mon = H.mon := by
        funext i j n
        rw [normalForm F i j n, normalForm H i j n, ha, hb]
      cases F
      cases H
      congr
    · rintro ⟨a, b⟩
      refine ⟨⟨fun i j n => (frame b i)⁻¹ * a ^ n * frame b j,
        by simp [frame], ?_⟩, ?_⟩
      · intro i j k m n
        simp [zpow_add, mul_assoc]
      · simp [frame]
  · intro F
    simpa [frame] using normalForm F true true 1

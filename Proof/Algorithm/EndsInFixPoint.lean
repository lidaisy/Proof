import Proof.Algorithm.Definition

namespace Algorithm

open Proof (Program GlobName Expr)

theorem fixpoint_is_stable {c : Config} {G : GlobName} {L : Program}
    {hL : L.WellFormed} (hC : Solve.Star L (Config.start L hL) c)
    (h : InFixPoint c.fixpoints G)
    : Stable L c.fixpoints G (c.fixpoints.lookup G h) := by
  induction hC with
  | refl =>
    simp [Config.start, Config.fixpoints, FixPoints.lookup]
    sorry
  | tail hr hgrow ih =>
    induction hgrow with
    | step => exact ih h
    | suspend => exact ih h
    | cycle => sorry
    | @resume G₀ G₁ σ₀ σ₁ F S Q hst =>
      simp [Config.fixpoints, FixPoints.lookup] at ih h
      simp [Config.fixpoints, FixPoints.lookup]
      by_cases heq : G = G₀
      ·

        sorry
      · have hOldIFP : InFixPoint F G := InFixPoint.insert_other heq h
        obtain ⟨σ, hσ⟩ := hOldIFP
        have hOldStable : Stable L F G σ := by
          simpa only [hσ, Option.get_some] using ih ⟨σ, hσ⟩
        refine ⟨?_, ?_⟩
        · intro σ' hg
          simp [FixPoints.insert, heq, hσ]
          simp [FixPoints.insert, heq, hσ] at hg
          induction hg with
          | @rmInit e₁ e₂ K₁ K₂ hG hC₁ hC₂ =>
            have hC₁' : Calls0 σ F e₁ K₁ := sorry
            have hC₂' : Calls0 σ F e₂ K₂ := sorry
            have hOldGrow := Grow.rmInit hG hC₁' hC₂'
            exact hOldStable.left _ hOldGrow
          | @rmClosed C body K hrm hclass hcalls =>
            have hcalls' : Calls C σ F body K := sorry
            have hOldGrow := Grow.rmClosed hrm hclass hcalls'
            exact hOldStable.left _ hOldGrow
          | @retInit C e K D hrm hclass hK =>
            have hK' : KJ C σ F e K D := sorry
            have hOldGrow := Grow.retInit hrm hclass hK'
            exact hOldStable.left _ hOldGrow
          | @gfldOne e₁ e₂ K₁ D₁ hG hK =>
            have hK' : KJ0 σ F e₁ K₁ D₁ := sorry
            have hOldGrow := Grow.gfldOne hG hK'
            exact hOldStable.left _ hOldGrow
          | @gfldTwo e₁ e₂ K₂ D₂ hG hK =>
            have hK' : KJ0 σ F e₂ K₂ D₂ := sorry
            have hOldGrow := Grow.gfldTwo hG hK'
            exact hOldStable.left _ hOldGrow
          | @fld c C e₁ e₂ K₁ K₂ D₁ D₂ hre hK₁ hK₂ =>
            have hK₁' : KJC σ F c e₁ K₁ D₁ := sorry
            have hK₂' : KJC σ F c e₂ K₂ D₂ := sorry
            have hOldGrow := Grow.fld hre hK₁' hK₂'
            exact hOldStable.left _ hOldGrow
          | @param c e₁ e₂ K₁ K₂ D₁ D₂ hre hK₁ hK₂ =>
            have hK₁' : KJC σ F c e₁ K₁ D₁ := sorry
            have hK₂' : KJC σ F c e₂ K₂ D₂ := sorry
            have hOldGrow := Grow.param hre hK₁' hK₂'
            exact hOldStable.left _ hOldGrow
          | @thisG c e₁ e₂ K D hre hK =>
            have hK' : KJC σ F c e₁ K D := sorry
            have hOldGrow := Grow.thisG hre hK'
            exact hOldStable.left _ hOldGrow
        · intro c i G' hre hn
          sorry
    | @next G₀ G₁ σ₀ F S hst hF =>
      simp [Config.fixpoints] at ih h
      sorry
    | @finish G₀ σ₀ F hst => sorry

def FilteredProgram (L : Program) (F : FixPoints) : Program :=
  L.filter (fun d => match d with
  | .cls _ => true
  | .obj o => decide (InFixPoint F o.name))

theorem stable_to_local_fixpoint {L : Program} {F : FixPoints}
    {G : GlobName} {σ : State G} (h : Stable L F G σ) :
    FixPoint G σ L F := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e₁ e₂ K₁ K₂ hobj hc₁ hc₂
    have hs := (h.1 _ (Grow.rmInit hobj hc₁ hc₂)).rm
    simpa [State.addRM] using hs
  · intro C body K hC hbody hc
    have hs := (h.1 _ (Grow.rmClosed hC hbody hc)).rm
    simpa [State.addRM] using hs
  · intro C e K Dp hC he hK
    have hs := (h.1 _ (Grow.retInit hC he hK)).ret C
    simpa [State.addRet] using hs
  · intro e₁ e₂ K₁ Dp hobj hK
    have hs := (h.1 _ (Grow.gfldOne hobj hK)).gfld₁
    simpa [State.GFld] using hs
  · intro e₁ e₂ K₂ Dp hobj hK
    have hs := (h.1 _ (Grow.gfldTwo hobj hK)).gfld₂
    simpa [State.GFld] using hs
  · intro c D e₁ e₂ K₁ K₂ Dp₁ Dp₂ hre hk₁ hk₂
    have hs := h.1 _ (Grow.fld hre hk₁ hk₂)
    constructor
    · simpa [State.addFldAt, State.Fld] using hs.fld₁ D
    · simpa [State.addFldAt, State.Fld] using hs.fld₂ D
  · intro c e₁ e₂ K₁ K₂ Dp₁ Dp₂ hre hk₁ hk₂ D hD
    have hs := (h.1 _ (Grow.param hre hk₁ hk₂)).param D
    change (σ.Param D ∪ ⋃ (_ : D ∈ Proof.classes K₁), K₂) ⊆ σ.Param D at hs
    intro p hp
    exact hs (Or.inr (Set.mem_iUnion.mpr ⟨hD, hp⟩))
  · intro G₀ c K₁ Dp₁ e₁ e₂ hre hk hG₀ D hD
    subst G₀
    have hs := (h.1 _ (Grow.thisG hre hk)).this D
    change (σ.This D ∪ ⋃ (_ : D ∈ Proof.classes K₁), Proof.objects K₁) ⊆ σ.This D at hs
    intro G' hG'
    exact hs (Or.inr (Set.mem_iUnion.mpr ⟨hD, hG'⟩))

private theorem hasObject_mem_globNames {L : Program} {G e₁ e₂}
    (hObj : L.HasObject G e₁ e₂) : G ∈ L.GlobNames := by
  induction L with
  | nil => simp [Program.HasObject] at hObj
  | cons d ds ih =>
    cases d with
    | cls cl =>
      simp [Program.HasObject, Program.GlobNames] at hObj ⊢
      exact ih hObj
    | obj ob =>
      simp [Program.HasObject, Program.GlobNames] at hObj ⊢
      rcases hObj with hObj | hObj
      · cases hObj
        simp
      · exact Or.inr (ih hObj)

theorem FilteredProgram.sub {L L' : Program} {F : FixPoints}
    (hF : L' = FilteredProgram L F)
    : ∀ d, d ∈ L' → d ∈ L := by
  subst L'
  intro d hd
  exact (List.mem_filter.mp hd).1

theorem FilteredProgram.object {L L' : Program} {G : GlobName}
    {F : FixPoints} (hF : L' = FilteredProgram L F) (hG : G ∈ L'.GlobNames)
    : InFixPoint F G := by
  subst L'
  induction L with
  | nil => simp [FilteredProgram, Program.GlobNames] at hG
  | cons d ds ih =>
    cases d with
    | cls cl =>
      exact ih (by simpa [FilteredProgram, Program.GlobNames] using hG)
    | obj ob =>
      by_cases h : InFixPoint F ob.name
      · simp [FilteredProgram, Program.GlobNames, h] at hG
        rcases hG with rfl | hG
        · exact h
        · exact ih hG
      · exact ih (by simpa [FilteredProgram, Program.GlobNames, h] using hG)

/-- Read the glued snapshot `F'` using local state `σ` and dependencies from `F`.
The snapshot contains `σ` and preserves all entries of `F`; `G` need not be in `F`.
Projection owners must be local or already solved in `F`. -/
theorem kj0_glue_bridge {G : GlobName} {σ : State G}
    {F F' : FixPoints} {L : Program} {e : Expr} {K : Set Proof.OPair}
    (hσ : F' G = some σ)
    (hF : ∀ H (τ : State H), F H = some τ → F' H = some τ)
    (hst : Stable L F G σ)
    (howners : ∀ {e i K}, RE G σ L none (Expr.proj e i) →
      Proof.KJ0 G F'.glue e K → ∀ p ∈ K, p.1 = G ∨ InFixPoint F p.1)
    (hre : RE G σ L none e) (h : Proof.KJ0 G F'.glue e K) :
    ∃ D, KJ0 σ F e K D := by
  revert hre
  induction h with
  | @proj e i K hk ih =>
    intro hre
    obtain ⟨D, hk'⟩ := ih (RE.proj hre)
    have hK := howners hre hk
    have hfields :
        (⋃ p, ⋃ hp : p ∈ K,
          if hG : p.1 = G then σ.Fld i p.2
          else (F.lookup p.1 ((hK p hp).resolve_left hG)).Fld i p.2) =
        ⋃ p ∈ K, F'.glue.Fld i p.1 p.2 := by
      apply Set.iUnion_congr
      intro p
      apply Set.iUnion_congr
      intro hp
      split
      · next heq => rw [heq, FixPoints.glue_fld hσ]
      · next hne =>
          obtain ⟨τ, hτ⟩ := (hK p hp).resolve_left hne
          rw [FixPoints.glue_fld (hF _ _ hτ), FixPoint.lookup_eq _ hτ]
    exact ⟨_, hfields ▸ KJ0.proj hK hk'⟩
  | @gproj H i =>
    intro hre
    have hin : InFixPoint F H := by
      by_contra hnot
      exact hst.2 none i H hre (Needs.gproj hnot)
    obtain ⟨τ, hτ⟩ := hin
    refine ⟨{H}, ?_⟩
    simpa only [FixPoints.glue_gfld (hF _ _ hτ), FixPoint.lookup_eq _ hτ] using
      (KJ0.gproj (σ := σ) (F := F) (i := i) ⟨τ, hτ⟩)
  | newC =>
    intro _
    exact ⟨_, KJ0.newC⟩
  | app _ ih =>
    intro hre
    obtain ⟨D, hk⟩ := ih (RE.app₁ hre)
    exact ⟨D, by simpa only [FixPoints.glue_ret hσ] using KJ0.app hk⟩
  | val =>
    intro _
    exact ⟨_, KJ0.val⟩

/-- Read a class body in the glued snapshot using its local state and solved dependencies. -/
theorem kj_glue_bridge {G : GlobName} {C : Proof.ClassName} {σ : State G}
    {F F' : FixPoints} {L : Program} {e : Expr} {K : Set Proof.OPair}
    (hσ : F' G = some σ)
    (hF : ∀ H (τ : State H), F H = some τ → F' H = some τ)
    (hst : Stable L F G σ)
    (howners : ∀ {e i K}, RE G σ L (some C) (Expr.proj e i) →
      Proof.KJ G C F'.glue e K → ∀ p ∈ K, p.1 = G ∨ InFixPoint F p.1)
    (hre : RE G σ L (some C) e) (h : Proof.KJ G C F'.glue e K) :
    ∃ D, KJ C σ F e K D := by
  revert hre
  induction h with
  | thisE =>
    intro _
    exact ⟨_, by simpa only [FixPoints.glue_this hσ] using (KJ.thisE (C := C))⟩
  | paramE =>
    intro _
    exact ⟨_, by simpa only [FixPoints.glue_param hσ] using (KJ.paramE (C := C))⟩
  | @proj e i K hk ih =>
    intro hre
    obtain ⟨D, hk'⟩ := ih (RE.proj hre)
    have hK := howners hre hk
    have hfields :
        (⋃ p, ⋃ hp : p ∈ K,
          if hG : p.1 = G then σ.Fld i p.2
          else (F.lookup p.1 ((hK p hp).resolve_left hG)).Fld i p.2) =
        ⋃ p ∈ K, F'.glue.Fld i p.1 p.2 := by
      apply Set.iUnion_congr
      intro p
      apply Set.iUnion_congr
      intro hp
      split
      · next heq => rw [heq, FixPoints.glue_fld hσ]
      · next hne =>
          obtain ⟨τ, hτ⟩ := (hK p hp).resolve_left hne
          rw [FixPoints.glue_fld (hF _ _ hτ), FixPoint.lookup_eq _ hτ]
    exact ⟨_, hfields ▸ KJ.proj hK hk'⟩
  | @gproj H i =>
    intro hre
    have hin : InFixPoint F H := by
      by_contra hnot
      exact hst.2 (some C) i H hre (Needs.gproj hnot)
    obtain ⟨τ, hτ⟩ := hin
    refine ⟨{H}, ?_⟩
    simpa only [FixPoints.glue_gfld (hF _ _ hτ), FixPoint.lookup_eq _ hτ] using
      (KJ.gproj (C := C) (σ := σ) (F := F) (i := i) ⟨τ, hτ⟩)
  | newC =>
    intro _
    exact ⟨_, KJ.newC⟩
  | app _ ih =>
    intro hre
    obtain ⟨D, hk⟩ := ih (RE.app₁ hre)
    exact ⟨_, by simpa only [FixPoints.glue_ret hσ] using KJ.app hk⟩
  | val =>
    intro _
    exact ⟨_, KJ.val⟩

/-- Translate calls in `F'.glue` back to the environment `F` used for stability. -/
theorem calls0_glue_bridge {G : GlobName} {σ : State G}
    {F F' : FixPoints} {L : Program} {e₁ : Expr}
    {K₁: Set Proof.ClassName} (hσ : F' G = some σ)
    (hF : ∀ H (τ : State H), F H = some τ → F' H = some τ)
    (hst : Stable L F G σ)
    (howners : ∀ {e i K}, RE G σ L none (Expr.proj e i) →
      Proof.KJ0 G F'.glue e K →
      ∀ p ∈ K, p.1 = G ∨ InFixPoint F p.1)
    (hre : RE G σ L none e₁)
    (h : Proof.Calls0 G F'.glue e₁ K₁)
    : Calls0 σ F e₁ K₁ := by
  revert hre
  induction h with
  | gproj =>
    intro _
    exact Calls0.gproj
  | proj _ ih =>
    intro hre
    exact Calls0.proj (ih (RE.proj hre))
  | newC _ _ ih₁ ih₂ =>
    intro hre
    exact Calls0.newC (ih₁ (RE.newC₁ hre)) (ih₂ (RE.newC₂ hre))
  | app hk _ _ ih₁ ih₂ =>
    intro hre
    obtain ⟨D, hk'⟩ := kj0_glue_bridge hσ hF hst howners (RE.app₁ hre) hk
    exact Calls0.app hk' (ih₁ (RE.app₁ hre)) (ih₂ (RE.app₂ hre))
  | val =>
    intro _
    exact Calls0.val

/-- Translate class-body calls back to the environment used for stability. -/
theorem calls_glue_bridge {G : GlobName} {C : Proof.ClassName} {σ : State G}
    {F F' : FixPoints} {L : Program} {e : Expr} {K : Set Proof.ClassName}
    (hσ : F' G = some σ)
    (hF : ∀ H (τ : State H), F H = some τ → F' H = some τ)
    (hst : Stable L F G σ)
    (howners : ∀ {e i K}, RE G σ L (some C) (Expr.proj e i) →
      Proof.KJ G C F'.glue e K → ∀ p ∈ K, p.1 = G ∨ InFixPoint F p.1)
    (hre : RE G σ L (some C) e) (h : Proof.Calls G C F'.glue e K) :
    Calls C σ F e K := by
  revert hre
  induction h with
  | thisE =>
    intro _
    exact Calls.thisE
  | paramE =>
    intro _
    exact Calls.paramE
  | gproj =>
    intro _
    exact Calls.gproj
  | proj _ ih =>
    intro hre
    exact Calls.proj (ih (RE.proj hre))
  | newC _ _ ih₁ ih₂ =>
    intro hre
    exact Calls.newC (ih₁ (RE.newC₁ hre)) (ih₂ (RE.newC₂ hre))
  | app hk _ _ ih₁ ih₂ =>
    intro hre
    obtain ⟨D, hk'⟩ := kj_glue_bridge hσ hF hst howners (RE.app₁ hre) hk
    exact Calls.app hk' (ih₁ (RE.app₁ hre)) (ih₂ (RE.app₂ hre))
  | val =>
    intro _
    exact Calls.val

/-- Bridge expression judgments in either an initializer or a class body. -/
theorem kjc_glue_bridge {G : GlobName} {σ : State G}
    {F F' : FixPoints} {L : Program} {c : Ctx} {e : Expr} {K : Set Proof.OPair}
    (hσ : F' G = some σ)
    (hF : ∀ H (τ : State H), F H = some τ → F' H = some τ)
    (hst : Stable L F G σ)
    (howners : ∀ {c e i K}, RE G σ L c (Expr.proj e i) →
      Proof.KJC G F'.glue c e K → ∀ p ∈ K, p.1 = G ∨ InFixPoint F p.1)
    (hre : RE G σ L c e) (h : Proof.KJC G F'.glue c e K) :
    ∃ D, KJC σ F c e K D := by
  cases c with
  | none => exact kj0_glue_bridge hσ hF hst (fun hre hk => howners hre hk) hre h
  | some C => exact kj_glue_bridge hσ hF hst (fun hre hk => howners hre hk) hre h

/-- Reachability in a glued state restricts to its local state in the full program. -/
theorem re_glue_bridge {G : GlobName} {σ : State G} {F : FixPoints}
    {L L' : Program} {c : Ctx} {e : Expr} (hσ : F G = some σ)
    (hL : ∀ d, d ∈ L' → d ∈ L) (h : Proof.RE F.glue L' G c e) :
    RE G σ L c e := by
  induction h with
  | init₁ hObj => exact RE.init₁ (hL _ hObj)
  | init₂ hObj => exact RE.init₂ (hL _ hObj)
  | body hRM hbody =>
    exact RE.body (by simpa only [FixPoints.glue_rm hσ] using hRM) (hL _ hbody)
  | proj _ ih => exact RE.proj ih
  | newC₁ _ ih => exact RE.newC₁ ih
  | newC₂ _ ih => exact RE.newC₂ ih
  | app₁ _ ih => exact RE.app₁ ih
  | app₂ _ ih => exact RE.app₂ ih

private theorem inFixPoint_of_glue_rm {F : FixPoints} {G : GlobName}
    {C : Proof.ClassName} (h : C ∈ F.glue.RM G) : InFixPoint F G := by
  cases hF : F G with
  | none => simp [FixPoints.glue, hF] at h
  | some σ => exact ⟨σ, hF⟩

theorem FilteredProgram.re_inFixPoint {F : FixPoints} {L : Program}
    {G : GlobName} {c : Ctx} {e : Expr}
    (h : Proof.RE F.glue (FilteredProgram L F) G c e) : InFixPoint F G := by
  induction h with
  | init₁ hObj => exact FilteredProgram.object rfl (hasObject_mem_globNames hObj)
  | init₂ hObj => exact FilteredProgram.object rfl (hasObject_mem_globNames hObj)
  | body hRM _ => exact inFixPoint_of_glue_rm hRM
  | proj _ ih => exact ih
  | newC₁ _ ih => exact ih
  | newC₂ _ ih => exact ih
  | app₁ _ ih => exact ih
  | app₂ _ ih => exact ih

-- State values can mention their own object and objects already solved when
-- they were computed. Solved states therefore mention only solved objects.
private structure State.OwnersIn {G : GlobName} (σ : State G)
    (P : GlobName → Prop) : Prop where
  param : ∀ C p, p ∈ σ.Param C → P p.1
  fld₁ : ∀ C p, p ∈ σ.Fld₁ C → P p.1
  fld₂ : ∀ C p, p ∈ σ.Fld₂ C → P p.1
  ret : ∀ C p, p ∈ σ.Ret C → P p.1
  gfld₁ : ∀ p, p ∈ σ.GFld₁ → P p.1
  gfld₂ : ∀ p, p ∈ σ.GFld₂ → P p.1
  this : ∀ C H, H ∈ σ.This C → P H

private theorem State.OwnersIn.mono {G : GlobName} {σ : State G}
    {P Q : GlobName → Prop} (h : σ.OwnersIn P) (hPQ : ∀ H, P H → Q H) :
    σ.OwnersIn Q :=
  ⟨fun C p hp => hPQ _ (h.param C p hp),
   fun C p hp => hPQ _ (h.fld₁ C p hp),
   fun C p hp => hPQ _ (h.fld₂ C p hp),
   fun C p hp => hPQ _ (h.ret C p hp),
   fun p hp => hPQ _ (h.gfld₁ p hp),
   fun p hp => hPQ _ (h.gfld₂ p hp),
   fun C H hH => hPQ _ (h.this C H hH)⟩

private theorem State.ownersIn_zero {G : GlobName} {P : GlobName → Prop} :
    (State.zero G).OwnersIn P := by
  constructor <;> simp [State.zero]

private theorem State.OwnersIn.fld {G : GlobName} {σ : State G}
    {P : GlobName → Prop} (h : σ.OwnersIn P) (i : Proof.Idx) :
    ∀ C p, p ∈ σ.Fld i C → P p.1 := by
  cases i
  · exact h.fld₁
  · exact h.fld₂

private theorem State.OwnersIn.gfld {G : GlobName} {σ : State G}
    {P : GlobName → Prop} (h : σ.OwnersIn P) (i : Proof.Idx) :
    ∀ p, p ∈ σ.GFld i → P p.1 := by
  cases i
  · exact h.gfld₁
  · exact h.gfld₂

private theorem kj_owners {G : GlobName} {σ : State G} {F : FixPoints}
    {C : Proof.ClassName} {e : Expr} {K : Set Proof.OPair} {D : Set GlobName}
    {P : GlobName → Prop} (hσ : σ.OwnersIn P)
    (hF : ∀ H (τ : State H), F H = some τ → τ.OwnersIn P)
    (hG : P G) (h : KJ C σ F e K D) : ∀ p ∈ K, P p.1 := by
  induction h with
  | thisE =>
    intro p hp
    obtain ⟨H, hH, hp⟩ := Set.mem_iUnion₂.mp hp
    obtain rfl := Set.mem_singleton_iff.mp hp
    exact hσ.this _ _ hH
  | paramE => exact hσ.param _
  | proj howners _ _ =>
    intro p hp
    obtain ⟨q, hq, hp⟩ := Set.mem_iUnion₂.mp hp
    split at hp
    · exact hσ.fld _ _ _ hp
    · obtain ⟨τ, hτ⟩ := (howners q hq).resolve_left ‹q.1 ≠ G›
      rw [FixPoint.lookup_eq _ hτ] at hp
      exact (hF _ _ hτ).fld _ _ _ hp
  | gproj hSolved =>
    obtain ⟨τ, hτ⟩ := hSolved
    rw [FixPoint.lookup_eq _ hτ]
    exact (hF _ _ hτ).gfld _
  | newC => simpa using hG
  | app =>
    intro p hp
    obtain ⟨q, _, hp⟩ := Set.mem_iUnion₂.mp hp
    exact hσ.ret _ _ hp
  | val => simp

private theorem kj0_owners {G : GlobName} {σ : State G} {F : FixPoints}
    {e : Expr} {K : Set Proof.OPair} {D : Set GlobName}
    {P : GlobName → Prop} (hσ : σ.OwnersIn P)
    (hF : ∀ H (τ : State H), F H = some τ → τ.OwnersIn P)
    (hG : P G) (h : KJ0 σ F e K D) : ∀ p ∈ K, P p.1 := by
  induction h with
  | proj howners _ _ =>
    intro p hp
    obtain ⟨q, hq, hp⟩ := Set.mem_iUnion₂.mp hp
    split at hp
    · exact hσ.fld _ _ _ hp
    · obtain ⟨τ, hτ⟩ := (howners q hq).resolve_left ‹q.1 ≠ G›
      rw [FixPoint.lookup_eq _ hτ] at hp
      exact (hF _ _ hτ).fld _ _ _ hp
  | gproj hSolved =>
    obtain ⟨τ, hτ⟩ := hSolved
    rw [FixPoint.lookup_eq _ hτ]
    exact (hF _ _ hτ).gfld _
  | newC => simpa using hG
  | app =>
    intro p hp
    obtain ⟨q, _, hp⟩ := Set.mem_iUnion₂.mp hp
    exact hσ.ret _ _ hp
  | val => simp

private theorem kjc_owners {G : GlobName} {σ : State G} {F : FixPoints}
    {c : Ctx} {e : Expr} {K : Set Proof.OPair} {D : Set GlobName}
    {P : GlobName → Prop} (hσ : σ.OwnersIn P)
    (hF : ∀ H (τ : State H), F H = some τ → τ.OwnersIn P)
    (hG : P G) (h : KJC σ F c e K D) : ∀ p ∈ K, P p.1 := by
  cases c with
  | none => exact kj0_owners hσ hF hG h
  | some C => exact kj_owners hσ hF hG h

private theorem grow_owners {G : GlobName} {σ σ' : State G}
    {L : Program} {F : FixPoints} {P : GlobName → Prop}
    (hσ : σ.OwnersIn P)
    (hF : ∀ H (τ : State H), F H = some τ → τ.OwnersIn P)
    (hG : P G) (h : Grow L F G σ σ') : σ'.OwnersIn P := by
  cases h with
  | rmInit => exact { hσ with }
  | rmClosed => exact { hσ with }
  | retInit _ _ hK =>
    refine { hσ with ret := ?_ }
    intro C p hp
    simp only [State.addRet] at hp
    split at hp
    · exact hp.elim (hσ.ret _ _) (kj_owners hσ hF hG hK p)
    · exact hσ.ret _ _ hp
  | gfldOne _ hK =>
    refine { hσ with gfld₁ := ?_ }
    intro p hp
    exact hp.elim (hσ.gfld₁ p) (kj0_owners hσ hF hG hK p)
  | gfldTwo _ hK =>
    refine { hσ with gfld₂ := ?_ }
    intro p hp
    exact hp.elim (hσ.gfld₂ p) (kj0_owners hσ hF hG hK p)
  | fld _ hK₁ hK₂ =>
    refine { hσ with fld₁ := ?_, fld₂ := ?_ }
    · intro C p hp
      simp only [State.addFldAt, reduceCtorEq, ite_true, ite_false] at hp
      split at hp
      · exact hp.elim (hσ.fld₁ _ _) (kjc_owners hσ hF hG hK₁ p)
      · exact hσ.fld₁ _ _ hp
    · intro C p hp
      simp only [State.addFldAt, reduceCtorEq, ite_true, ite_false] at hp
      split at hp
      · exact hp.elim (hσ.fld₂ _ _) (kjc_owners hσ hF hG hK₂ p)
      · exact hσ.fld₂ _ _ hp
  | param _ _ hK₂ =>
    refine { hσ with param := ?_ }
    intro C p hp
    rcases hp with hp | hp
    · exact hσ.param _ _ hp
    · obtain ⟨_, hp⟩ := Set.mem_iUnion.mp hp
      exact kjc_owners hσ hF hG hK₂ p hp
  | thisG _ hK =>
    refine { hσ with this := ?_ }
    intro C H hH
    rcases hH with hH | hH
    · exact hσ.this _ _ hH
    · obtain ⟨_, p, hp, rfl⟩ := Set.mem_iUnion.mp hH
      exact kjc_owners hσ hF hG hK p hp

private def FixPoints.OwnersClosed (F : FixPoints) : Prop :=
  ∀ G (σ : State G), F G = some σ → σ.OwnersIn (InFixPoint F)

private theorem FixPoints.OwnersClosed.insert {F : FixPoints}
    {G : GlobName} {σ : State G} (hF : F.OwnersClosed)
    (hσ : σ.OwnersIn (fun H => H = G ∨ InFixPoint F H)) :
    (F.insert G σ).OwnersClosed := by
  intro H τ hτ
  by_cases heq : H = G
  · subst H
    have heqσ : σ = τ := Option.some.inj (FixPoints.insert_self.symm.trans hτ)
    subst τ
    apply hσ.mono
    intro H hH
    rcases hH with rfl | hH
    · exact InFixPoint.insert
    · exact hH.mono_insert
  · have hτF : F H = some τ := by simpa only [FixPoints.insert_other heq] using hτ
    exact (hF _ _ hτF).mono (fun _ => InFixPoint.mono_insert)

private def Config.OwnersClosed : Config → Prop
  | .mk G σ F S _ => F.OwnersClosed ∧
      σ.OwnersIn (fun H => H = G ∨ InFixPoint F H) ∧
      ∀ s ∈ S, s.2.OwnersIn (fun H => H = s.1 ∨ InFixPoint F H)
  | .done F => F.OwnersClosed
  | .cycle _ => True

private theorem config_owners_closed {L : Program} {hL : L.WellFormed}
    {c : Config} (hC : Solve.Star L (Config.start L hL) c) : c.OwnersClosed := by
  induction hC with
  | refl =>
    refine ⟨?_, State.ownersIn_zero, ?_⟩
    · intro G σ hσ
      cases hσ
    · simp
  | tail _ hstep ih =>
    cases hstep with
    | step hgrow =>
      obtain ⟨hF, hσ, hS⟩ := ih
      exact ⟨hF, grow_owners hσ (fun H τ hτ =>
        (hF H τ hτ).mono (fun _ => Or.inr)) (Or.inl rfl) hgrow, hS⟩
    | suspend =>
      obtain ⟨hF, hσ, hS⟩ := ih
      refine ⟨hF, State.ownersIn_zero, ?_⟩
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · exact hσ
      · exact hS _ hs
    | cycle => trivial
    | @resume G G' σ σ' F S Q _ =>
      obtain ⟨hF, hσ, hS⟩ := ih
      refine ⟨hF.insert hσ, ?_, ?_⟩
      · exact (hS ⟨G', σ'⟩ (by simp)).mono
          (fun _ h => h.imp_right InFixPoint.mono_insert)
      · intro s hs
        exact (hS s (List.mem_cons_of_mem _ hs)).mono
          (fun _ h => h.imp_right InFixPoint.mono_insert)
    | next =>
      obtain ⟨hF, hσ, _⟩ := ih
      exact ⟨hF.insert hσ, State.ownersIn_zero, by simp⟩
    | finish => exact ih.1.insert ih.2.1

private theorem kj_decl_owners {G : GlobName} {σ : State G} {L : Program}
    {Sg : Proof.Sigma} {C : Proof.ClassName} {e : Expr} {K : Set Proof.OPair}
    {P : GlobName → Prop}
    (hRead : ∀ H, P H → (State.ofSigma Sg H).OwnersIn P) (hG : P G)
    (hGlobal : ∀ c H i, RE G σ L c (Expr.gproj H i) → P H)
    (hre : RE G σ L (some C) e) (hK : Proof.KJ G C Sg e K) :
    ∀ p ∈ K, P p.1 := by
  revert hre
  induction hK with
  | thisE =>
    intro _ p hp
    obtain ⟨H, hH, hp⟩ := Set.mem_iUnion₂.mp hp
    obtain rfl := Set.mem_singleton_iff.mp hp
    exact (hRead G hG).this _ _ hH
  | paramE => exact fun _ => (hRead G hG).param _
  | @proj e i K hk ih =>
    intro hre p hp
    obtain ⟨q, hq, hp⟩ := Set.mem_iUnion₂.mp hp
    have hqOwners := hRead q.1 (ih (RE.proj hre) q hq)
    cases i
    · exact hqOwners.fld₁ _ _ hp
    · exact hqOwners.fld₂ _ _ hp
  | @gproj H i =>
    intro hre
    have hOwners := hRead H (hGlobal _ _ _ hre)
    cases i
    · exact hOwners.gfld₁
    · exact hOwners.gfld₂
  | newC => exact fun _ => by simpa using hG
  | app =>
    intro _ p hp
    obtain ⟨q, _, hp⟩ := Set.mem_iUnion₂.mp hp
    exact (hRead G hG).ret _ _ hp
  | val => simp

private theorem kj0_decl_owners {G : GlobName} {σ : State G} {L : Program}
    {Sg : Proof.Sigma} {e : Expr} {K : Set Proof.OPair} {P : GlobName → Prop}
    (hRead : ∀ H, P H → (State.ofSigma Sg H).OwnersIn P) (hG : P G)
    (hGlobal : ∀ c H i, RE G σ L c (Expr.gproj H i) → P H)
    (hre : RE G σ L none e) (hK : Proof.KJ0 G Sg e K) : ∀ p ∈ K, P p.1 := by
  revert hre
  induction hK with
  | @proj e i K hk ih =>
    intro hre p hp
    obtain ⟨q, hq, hp⟩ := Set.mem_iUnion₂.mp hp
    have hqOwners := hRead q.1 (ih (RE.proj hre) q hq)
    cases i
    · exact hqOwners.fld₁ _ _ hp
    · exact hqOwners.fld₂ _ _ hp
  | @gproj H i =>
    intro hre
    have hOwners := hRead H (hGlobal _ _ _ hre)
    cases i
    · exact hOwners.gfld₁
    · exact hOwners.gfld₂
  | newC => exact fun _ => by simpa using hG
  | app =>
    intro _ p hp
    obtain ⟨q, _, hp⟩ := Set.mem_iUnion₂.mp hp
    exact (hRead G hG).ret _ _ hp
  | val => simp

private theorem projection_owners {L : Program} {hL : L.WellFormed}
    {G₀ G : GlobName} {σ₀ : State G₀} {σ : State G} {F : FixPoints}
    {S : Stack} {Q : Queue} {c : Ctx} {e : Expr} {i : Proof.Idx}
    {K : Set Proof.OPair}
    (hC : Solve.Star L (Config.start L hL) (.mk G₀ σ₀ F S Q))
    (hσ : (F.insert G₀ σ₀) G = some σ)
    (hre : RE G σ L c (Expr.proj e i))
    (hK : Proof.KJC G (F.insert G₀ σ₀).glue c e K)
    (hStable : Stable L F G σ) : ∀ p ∈ K, p.1 = G ∨ InFixPoint F p.1 := by
  obtain ⟨hF, hσ₀, _⟩ := config_owners_closed hC
  have hFresh : ¬ InFixPoint F G₀ := (config_wellformed hC).2.1
  have hLocal : σ.OwnersIn (fun H => H = G ∨ InFixPoint F H) := by
    by_cases heq : G = G₀
    · subst G
      have heqσ : σ₀ = σ := Option.some.inj (FixPoints.insert_self.symm.trans hσ)
      subst σ
      exact hσ₀
    · have hσF : F G = some σ := by simpa only [FixPoints.insert_other heq] using hσ
      exact (hF _ _ hσF).mono (fun _ => Or.inr)
  have hRead : ∀ H, H = G ∨ InFixPoint F H →
      (State.ofSigma (F.insert G₀ σ₀).glue H).OwnersIn
        (fun H => H = G ∨ InFixPoint F H) := by
    intro H hH
    have hState : ∃ τ : State H, (F.insert G₀ σ₀) H = some τ ∧
        τ.OwnersIn (fun H => H = G ∨ InFixPoint F H) := by
      rcases hH with rfl | ⟨τ, hτ⟩
      · exact ⟨σ, hσ, hLocal⟩
      · have hne : H ≠ G₀ := by
          rintro rfl
          exact hFresh ⟨τ, hτ⟩
        exact ⟨τ, by simpa only [FixPoints.insert_other hne] using hτ,
          (hF _ _ hτ).mono (fun _ => Or.inr)⟩
    obtain ⟨τ, hτ, hOwners⟩ := hState
    have hSlice : State.ofSigma (F.insert G₀ σ₀).glue H = τ := by
      cases τ
      simp [State.ofSigma, FixPoints.glue, hτ]
    exact hSlice ▸ hOwners
  have hGlobal : ∀ c H i, RE G σ L c (Expr.gproj H i) →
      H = G ∨ InFixPoint F H := by
    intro c H i hre
    apply Or.inr
    by_contra hnot
    exact hStable.2 c i H hre (Needs.gproj hnot)
  cases c with
  | none => exact kj0_decl_owners hRead (Or.inl rfl) hGlobal (RE.proj hre) hK
  | some C => exact kj_decl_owners hRead (Or.inl rfl) hGlobal (RE.proj hre) hK

/-- Inserting a stable state from a reachable configuration gives a declarative fixpoint. -/
private theorem stable_insert_is_decl_fixpoint {L : Program} {hL : L.WellFormed}
    {G₀ : GlobName} {σ₀ : State G₀} {F : FixPoints} {S : Stack} {Q : Queue}
    (hC : Solve.Star L (Config.start L hL) (.mk G₀ σ₀ F S Q))
    (hst : Stable L F G₀ σ₀) :
    Proof.FixPoint (F.insert G₀ σ₀).glue (FilteredProgram L (F.insert G₀ σ₀)) := by
  have hFresh : ¬ InFixPoint F G₀ := (config_wellformed hC).2.1
  have hPreserved : ∀ H (τ : State H),
      F H = some τ → (F.insert G₀ σ₀) H = some τ := by
    intro H τ hτ
    have hne : H ≠ G₀ := by
      rintro rfl
      exact hFresh ⟨τ, hτ⟩
    rw [FixPoints.insert_other hne]
    exact hτ
  -- Both the newly solved object and the old entries are stable over `F`.
  have hStable {G : GlobName} {σ : State G}
      (hσ : (F.insert G₀ σ₀) G = some σ) : Stable L F G σ := by
    by_cases heq : G = G₀
    · subst G
      have heqσ : σ₀ = σ := Option.some.inj (FixPoints.insert_self.symm.trans hσ)
      subst σ
      exact hst
    · have hσF : F G = some σ := by
        simpa only [FixPoints.insert_other heq] using hσ
      have hs := fixpoint_is_stable hC (show InFixPoint F G from ⟨σ, hσF⟩)
      simpa only [Config.fixpoints, FixPoint.lookup_eq _ hσF] using hs
  -- Reachability keeps projection owners local or already solved in `F`.
  have howners : ∀ {G : GlobName} {σ : State G},
      (F.insert G₀ σ₀) G = some σ →
      ∀ {c e i K}, RE G σ L c (Expr.proj e i) →
      Proof.KJC G (F.insert G₀ σ₀).glue c e K →
      ∀ p ∈ K, p.1 = G ∨ InFixPoint F p.1 := by
    intro G σ hσ c e i K hre hK
    exact projection_owners hC hσ hre hK (hStable hσ)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro G e₁ e₂ K₁ K₂ hObj hC₁ hC₂
    obtain ⟨σ, hσ⟩ := FilteredProgram.object rfl (hasObject_mem_globNames hObj)
    have hSt := hStable hσ
    have hLocalFix := stable_to_local_fixpoint hSt
    have hObjL : Program.HasObject L G e₁ e₂ := FilteredProgram.sub rfl _ hObj
    have hCalls₁ : Calls0 σ F e₁ K₁ :=
      calls0_glue_bridge hσ hPreserved hSt (fun hre hk => howners hσ hre hk)
        (RE.init₁ hObjL) hC₁
    have hCalls₂ : Calls0 σ F e₂ K₂ :=
      calls0_glue_bridge hσ hPreserved hSt (fun hre hk => howners hσ hre hk)
        (RE.init₂ hObjL) hC₂
    simpa only [FixPoints.glue_rm hσ] using hLocalFix.rm_init hObjL hCalls₁ hCalls₂
  · intro G C body K hRM hclass hC
    obtain ⟨σ, hσ⟩ := inFixPoint_of_glue_rm hRM
    have hSt := hStable hσ
    have hLocalFix := stable_to_local_fixpoint hSt
    rw [FixPoints.glue_rm hσ] at hRM ⊢
    have hclassL : Program.HasClass L C body := FilteredProgram.sub rfl _ hclass
    have hCalls : Calls C σ F body K :=
      calls_glue_bridge hσ hPreserved hSt (fun hre hk => howners hσ hre hk)
        (RE.body hRM hclassL) hC
    exact hLocalFix.rm_closed hRM hclassL hCalls
  · intro G C e K hRM hclass hK
    obtain ⟨σ, hσ⟩ := inFixPoint_of_glue_rm hRM
    have hSt := hStable hσ
    have hLocalFix := stable_to_local_fixpoint hSt
    rw [FixPoints.glue_rm hσ] at hRM
    rw [FixPoints.glue_ret hσ]
    have hclassL : Program.HasClass L C e := FilteredProgram.sub rfl _ hclass
    obtain ⟨Dp, hK'⟩ :=
      kj_glue_bridge hσ hPreserved hSt (fun hre hk => howners hσ hre hk)
        (RE.body hRM hclassL) hK
    exact hLocalFix.ret_init hRM hclassL hK'
  · intro G e₁ e₂ K₁ hObj hK
    obtain ⟨σ, hσ⟩ := FilteredProgram.object rfl (hasObject_mem_globNames hObj)
    have hSt := hStable hσ
    have hLocalFix := stable_to_local_fixpoint hSt
    have hObjL : Program.HasObject L G e₁ e₂ := FilteredProgram.sub rfl _ hObj
    obtain ⟨Dp, hK'⟩ :=
      kj0_glue_bridge hσ hPreserved hSt (fun hre hk => howners hσ hre hk)
        (RE.init₁ hObjL) hK
    simpa only [FixPoints.glue_gfld hσ] using hLocalFix.gfld_init_one hObjL hK'
  · intro G e₁ e₂ K₂ hObj hK
    obtain ⟨σ, hσ⟩ := FilteredProgram.object rfl (hasObject_mem_globNames hObj)
    have hSt := hStable hσ
    have hLocalFix := stable_to_local_fixpoint hSt
    have hObjL : Program.HasObject L G e₁ e₂ := FilteredProgram.sub rfl _ hObj
    obtain ⟨Dp, hK'⟩ :=
      kj0_glue_bridge hσ hPreserved hSt (fun hre hk => howners hσ hre hk)
        (RE.init₂ hObjL) hK
    simpa only [FixPoints.glue_gfld hσ] using hLocalFix.gfld_init_two hObjL hK'
  · intro G c D e₁ e₂ K₁ K₂ hRE hK₁ hK₂
    obtain ⟨σ, hσ⟩ := FilteredProgram.re_inFixPoint hRE
    have hSt := hStable hσ
    have hLocalFix := stable_to_local_fixpoint hSt
    have hre : RE G σ L c (Expr.newC D e₁ e₂) :=
      re_glue_bridge hσ (FilteredProgram.sub rfl) hRE
    obtain ⟨Dp₁, hK₁'⟩ := kjc_glue_bridge hσ hPreserved hSt (howners hσ) (RE.newC₁ hre) hK₁
    obtain ⟨Dp₂, hK₂'⟩ := kjc_glue_bridge hσ hPreserved hSt (howners hσ) (RE.newC₂ hre) hK₂
    simpa only [FixPoints.glue_fld hσ] using hLocalFix.fld_re hre hK₁' hK₂'
  · intro G c e₁ e₂ K₁ K₂ hRE hK₁ hK₂
    obtain ⟨σ, hσ⟩ := FilteredProgram.re_inFixPoint hRE
    have hSt := hStable hσ
    have hLocalFix := stable_to_local_fixpoint hSt
    have hre : RE G σ L c (Expr.app e₁ e₂) :=
      re_glue_bridge hσ (FilteredProgram.sub rfl) hRE
    obtain ⟨Dp₁, hK₁'⟩ := kjc_glue_bridge hσ hPreserved hSt (howners hσ) (RE.app₁ hre) hK₁
    obtain ⟨Dp₂, hK₂'⟩ := kjc_glue_bridge hσ hPreserved hSt (howners hσ) (RE.app₂ hre) hK₂
    simpa only [FixPoints.glue_param hσ] using hLocalFix.param_re hre hK₁' hK₂'
  · intro G Gs c K₁ e₁ e₂ hRE hK hGs
    obtain ⟨σ, hσ⟩ := FilteredProgram.re_inFixPoint hRE
    have hSt := hStable hσ
    have hLocalFix := stable_to_local_fixpoint hSt
    have hre : RE G σ L c (Expr.app e₁ e₂) :=
      re_glue_bridge hσ (FilteredProgram.sub rfl) hRE
    obtain ⟨Dp, hK'⟩ := kjc_glue_bridge hσ hPreserved hSt (howners hσ) (RE.app₁ hre) hK
    simpa only [FixPoints.glue_this hσ] using hLocalFix.this_re hre hK' hGs

theorem algo_fixpoint_is_decl_fixpoint {c : Config}
    {L L' : Program} {hL : L.WellFormed}
    (hC : Solve.Star L (Config.start L hL) c)
    (hF : L' = FilteredProgram L c.fixpoints)
    : Proof.FixPoint c.fixpoints.glue L' := by
  have empty_fixpoint {L' : Program} (hEmpty : ∀ G, G ∉ L'.GlobNames) :
      Proof.FixPoint (FixPoints.glue (fun _ => none)) L' := by
    have hNoObj : ∀ {G e₁ e₂}, ¬ L'.HasObject G e₁ e₂ := by
      intro G e₁ e₂ hObj
      exact hEmpty G (hasObject_mem_globNames hObj)
    have hNoRE : ∀ {G c e}, ¬ Proof.RE (FixPoints.glue (fun _ => none)) L' G c e := by
      intro G c e hRE
      induction hRE with
      | init₁ hObj => exact hNoObj hObj
      | init₂ hObj => exact hNoObj hObj
      | body hRM _ => simp [FixPoints.glue] at hRM
      | proj _ ih => exact ih
      | newC₁ _ ih => exact ih
      | newC₂ _ ih => exact ih
      | app₁ _ ih => exact ih
      | app₂ _ ih => exact ih
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro G e₁ e₂ K₁ K₂ hObj _ _
      exact (hNoObj hObj).elim
    · intro G C body K hRM _ _
      simp [FixPoints.glue] at hRM
    · intro G C e K hRM _ _
      simp [FixPoints.glue] at hRM
    · intro G e₁ e₂ K₁ hObj _
      exact (hNoObj hObj).elim
    · intro G e₁ e₂ K₂ hObj _
      exact (hNoObj hObj).elim
    · intro G c D e₁ e₂ K₁ K₂ hRE _ _
      exact (hNoRE hRE).elim
    · intro G c e₁ e₂ K₁ K₂ hRE _ _
      exact (hNoRE hRE).elim
    · intro G G₀ c K₁ e₁ e₂ hRE _ _
      exact (hNoRE hRE).elim
  induction hC generalizing L' with
  | refl =>
    apply empty_fixpoint
    intro G hG
    have h := FilteredProgram.object hF hG
    simp [Config.start, Config.fixpoints, InFixPoint] at h
  | tail hr hgrow ih =>
    induction hgrow with
    | step => exact ih hF
    | suspend => exact ih hF
    | cycle =>
      apply empty_fixpoint
      intro G hG
      have h := FilteredProgram.object hF hG
      simp [Config.fixpoints, InFixPoint] at h
    | resume hst =>
      subst L'
      exact stable_insert_is_decl_fixpoint hr hst
    | next hst _ =>
      subst L'
      exact stable_insert_is_decl_fixpoint hr hst
    | finish hst =>
      subst L'
      exact stable_insert_is_decl_fixpoint hr hst

theorem solve_done_fixpoint {L : Program} {F : FixPoints} {hL : L.WellFormed}
    (h : Solve.Star L (Config.start L hL) (.done F)) : Proof.FixPoint F.glue L := by
  have hremove (Q : Queue) (G H : GlobName) (hH : H ∈ Q) :
      H = G ∨ H ∈ Q.remove G := by
    induction Q with
    | nil => simp at hH
    | cons g gs ih =>
      by_cases hg : g = G
      · subst g
        simpa [Queue.remove] using hH
      · simp only [List.mem_cons] at hH
        rcases hH with rfl | hH
        · exact Or.inr (by simp [Queue.remove, hg])
        · rcases ih hH with heq | hmem
          · exact Or.inl heq
          · exact Or.inr (by simp [Queue.remove, hg, hmem])
  -- Every program object remains current, suspended, queued, or solved.
  have hcovered {c : Config} (hc : Solve.Star L (Config.start L hL) c) :
      match c with
      | .mk G _ F S Q => ∀ H ∈ L.GlobNames,
          H = G ∨ H ∈ S.globs ∨ H ∈ Q ∨ InFixPoint F H
      | .done F => ∀ H ∈ L.GlobNames, InFixPoint F H
      | .cycle _ => True := by
    induction hc with
    | refl =>
      intro H hH
      rcases List.exists_cons_of_ne_nil hL.1 with ⟨G, Q, hnames⟩
      simpa [Config.start, hnames, Stack.globs, InFixPoint] using hH
    | tail _ hstep ih =>
      cases hstep with
      | step => exact ih
      | suspend =>
        intro H hH
        rcases ih H hH with hcur | hstack | hqueue | hfix
        · exact Or.inr (Or.inl (by simp [Stack.globs, hcur]))
        · exact Or.inr (Or.inl (by simpa [Stack.globs] using Or.inr hstack))
        · rcases hremove _ _ _ hqueue with heq | hmem
          · exact Or.inl heq
          · exact Or.inr (Or.inr (Or.inl hmem))
        · exact Or.inr (Or.inr (Or.inr hfix))
      | cycle => trivial
      | resume =>
        intro H hH
        rcases ih H hH with hcur | hstack | hqueue | hfix
        · subst H
          exact Or.inr (Or.inr (Or.inr InFixPoint.insert))
        · simp only [Stack.globs, List.map_cons, List.mem_cons] at hstack
          rcases hstack with heq | hmem
          · exact Or.inl heq
          · exact Or.inr (Or.inl hmem)
        · exact Or.inr (Or.inr (Or.inl hqueue))
        · exact Or.inr (Or.inr (Or.inr hfix.mono_insert))
      | next =>
        intro H hH
        rcases ih H hH with hcur | hstack | hqueue | hfix
        · subst H
          exact Or.inr (Or.inr (Or.inr InFixPoint.insert))
        · simp [Stack.globs] at hstack
        · rcases List.mem_cons.mp hqueue with heq | hmem
          · exact Or.inl heq
          · exact Or.inr (Or.inr (Or.inl hmem))
        · exact Or.inr (Or.inr (Or.inr hfix.mono_insert))
      | finish =>
        intro H hH
        rcases ih H hH with hcur | hstack | hqueue | hfix
        · subst H
          exact InFixPoint.insert
        · simp [Stack.globs] at hstack
        · simp at hqueue
        · exact hfix.mono_insert
  have hFil : L = FilteredProgram L F := by
    symm
    apply List.filter_eq_self.mpr
    intro d hd
    cases d with
    | cls cl => rfl
    | obj ob =>
      exact decide_eq_true (hcovered h ob.name
        (hasObject_mem_globNames (show L.HasObject ob.name ob.init₁ ob.init₂ from hd)))
  exact algo_fixpoint_is_decl_fixpoint h hFil

end Algorithm

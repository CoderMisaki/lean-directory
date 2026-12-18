import LeanBunker.Model.Trace

open LeanBunker.Model

/-- Invariant: a pending proposal is on a finalized bunker, and every set
    approval bit is backed by an oracle-accepted signature for that slot's
    current key, at the current nonce, over the pending hash. -/
private def ApprovalBacked {T : Sorts} (o : Oracle T) (s : State T) : Prop :=
  (s.pending = true → s.finalized = true) ∧
  ∀ i : Slot, s.approvals i = true →
    s.pending = true ∧ s.present i = true ∧ i.val < s.keyCount ∧
      ∃ σ : T.Sig, o.valid (s.keys i) s.nonce s.pendingHash σ = .ok true

private theorem approvalBacked_step {T : Sorts} (o : Oracle T) {s s' : State T}
    {i : Instr T} (hs : ApprovalBacked o s) (h : step o s i = .ok s') :
    ApprovalBacked o s' := by
  cases i with
  | addKey c sg idx raw =>
    obtain ⟨-, -, hf, hi, k, hk, hp, -, hs'⟩ := step_addKey_ok h
    subst hs'
    constructor
    · intro hpend
      exact absurd (hs.1 hpend) (by rw [hf]; simp)
    · intro j hj
      obtain ⟨hpend, -, -, -, -⟩ := hs.2 j hj
      have hfin := hs.1 hpend
      rw [hf] at hfin
      cases hfin
  | finalize c sg =>
    obtain ⟨-, -, -, -, -, hs'⟩ := step_finalize_ok h
    subst hs'
    constructor
    · intro _
      rfl
    · intro j hj
      exact hs.2 j hj
  | propose hash idx σ =>
    obtain ⟨hf, hi, hk, hp, hval, hcase⟩ := step_propose_ok h
    rcases hcase with ⟨hpend, hhash, happ, hs'⟩ | ⟨hnot, hs'⟩
    · subst hs'
      constructor
      · intro _
        exact hf
      · intro j hj
        by_cases hjj : j = ⟨idx, hi⟩
        · subst hjj
          exact ⟨hpend, hp, hk, σ, by rw [hhash]; exact hval⟩
        · have hj' : s.approvals j = true := by
            simpa [setBit, hjj] using hj
          exact hs.2 j hj'
    · subst hs'
      constructor
      · intro _
        exact hf
      · intro j hj
        have hjj : j = ⟨idx, hi⟩ := by
          simpa [onlyBit] using hj
        subst hjj
        exact ⟨rfl, hp, hk, σ, hval⟩
  | approve idx σ =>
    obtain ⟨hf, hpend, hi, hk, hp, happ, hval, hs'⟩ := step_approve_ok h
    subst hs'
    constructor
    · intro _
      exact hf
    · intro j hj
      by_cases hjj : j = ⟨idx, hi⟩
      · subst hjj
        exact ⟨hpend, hp, hk, σ, hval⟩
      · have hj' : s.approvals j = true := by
          simpa [setBit, hjj] using hj
        exact hs.2 j hj'
  | execute b c =>
    obtain ⟨-, -, -, -, -, hrun⟩ := step_execute_ok h
    obtain ⟨ks, t, -, hs'⟩ := runAction_ok hrun
    subst hs'
    constructor
    · intro hpend
      cases hpend
    · intro j hj
      simp [noBits] at hj
  | executeWithSigs es b c =>
    obtain ⟨-, -, -, -, -, hrun⟩ := step_executeWithSigs_ok h
    obtain ⟨ks, t, -, hs'⟩ := runAction_ok hrun
    subst hs'
    constructor
    · intro hpend
      cases hpend
    · intro j hj
      simp [noBits] at hj

theorem LeanBunker.Model.execute_backed_by_current_signatures {T : Sorts} (o : Oracle T)
    (s s' : State T) (action : T.Bytes) (ctx : T.Ctx) (hr : Reachable o s)
    (h : step o s (.execute action ctx) = .ok s') :
    ∃ S : List Slot, S.Nodup ∧ s.threshold ≤ S.length ∧
      ∀ i ∈ S, s.present i = true ∧ i.val < s.keyCount ∧
        ∃ σ : T.Sig, o.valid (s.keys i) s.nonce (o.sha action) σ = .ok true := by
  obtain ⟨a, t, n, zk, zh, s0, tr, hi, hruns⟩ := hr
  have h0 : ApprovalBacked o s0 := by
    unfold init at hi
    split at hi
    · cases hi
      constructor
      · intro hpend
        cases hpend
      · intro j hj
        simp [noBits] at hj
    · cases hi
  have hsQ : ApprovalBacked o s := by
    rw [← hruns]
    exact runs_preserves (ApprovalBacked o) o
      (fun s s' i hs h => approvalBacked_step o hs h) tr s0 h0
  obtain ⟨-, -, hq, hsha, -, -⟩ := step_execute_ok h
  refine ⟨allSlots.filter
    (fun j => s.approvals j && s.present j && decide (j.val < s.keyCount)), ?_, hq, ?_⟩
  · exact List.Sublist.nodup List.filter_sublist allSlots_nodup
  · intro i hi
    rw [List.mem_filter] at hi
    obtain ⟨-, happ⟩ := hi
    simp only [Bool.and_eq_true, decide_eq_true_eq] at happ
    obtain ⟨⟨happ, hpres⟩, hlt⟩ := happ
    obtain ⟨-, -, -, σ, hσ⟩ := hsQ.2 i happ
    exact ⟨hpres, hlt, σ, by rw [hsha]; exact hσ⟩

(* Sharper bounds through the common fifth-order term.
   This file does not change the proof in Result.v. *)
Require Export Result.
Open Scope R_scope.

Definition plo6 (x : R) := phi4 x - x^6/252.
Definition tri5 (x : R) := tri_lo x + 16*x^5/1155.
Definition tri6 (x : R) := tri5 x - 1528*x^6/45045.

Ltac res6 :=
  unfold ord_res,tri_res,ord_drop,tri_drop,tri6,tri5,tri_lo,tri_hi,plo6,phi4,plo.
Ltac at_zero6 := res6; rewrite ?Rplus_0_r, ?Rminus_0_r, ?ln_1; field.
Ltac diff6 := intros x hx; res6;
  auto_derive; [repeat split; lra | field; repeat split; nra].

Lemma ord_step6 (s : R) (hs : 0 < s) :
  plo6 s - plo6 (s/(1+s)) < ord_drop s.
Proof.
  assert (K : 0 < - ord_res plo6 s).
  { apply (positive_step (fun x => - ord_res plo6 x)
         (fun x => x^8*(5*x^4+35*x^3+98*x^2+126*x+63)/(210*(1+x)^7)) s hs).
    - at_zero6.
    - diff6.
    - intros x hx. apply Rdiv_lt_0_compat.
      + apply Rmult_lt_0_compat; [apply pow_lt; lra|].
        pose proof (pow_lt x 3 (proj1 hx)).
        pose proof (pow_lt x 4 (proj1 hx)). nra.
      + apply Rmult_lt_0_compat; [lra | apply pow_lt; lra]. }
  unfold ord_res in K. lra.
Qed.

Lemma tri_step5 (s : R) (hs : 0 < s) (hs' : s < 1) :
  tri_drop s < tri5 (s^2/(1-s)) - tri5 (s^2/(1+s)).
Proof.
  assert (K : 0 < tri_res tri5 s).
  { apply (positive_step (tri_res tri5)
         (fun x => 32*x^12*(191-26*x^2-5*x^4)/(1155*(1-x^2)^6)) s hs).
    - at_zero6.
    - diff6.
    - intros x hx. assert (x^2 < 1) by nra. assert (x^4 < 1) by nra.
      apply Rdiv_lt_0_compat.
      + apply Rmult_lt_0_compat; [|lra].
        apply Rmult_lt_0_compat; [lra | apply pow_lt; lra].
      + apply Rmult_lt_0_compat; [lra | apply pow_lt; lra]. }
  unfold tri_res in K. lra.
Qed.

Lemma tri_step6 (s : R) (hs : 0 < s) (hs' : s < 1) :
  tri6 (s^2/(1-s)) - tri6 (s^2/(1+s)) < tri_drop s.
Proof.
  assert (K : 0 < -tri_res tri6 s).
  { apply (positive_step (fun x => -tri_res tri6 x)
         (fun x => 128*x^14*(3045+266*x^2-255*x^4)/(15015*(1-x^2)^7)) s hs).
    - at_zero6.
    - diff6.
    - intros x hx. assert (x^2 < 1) by nra. assert (x^4 < 1) by nra.
      apply Rdiv_lt_0_compat.
      + apply Rmult_lt_0_compat; [|nra].
        apply Rmult_lt_0_compat; [lra | apply pow_lt; lra].
      + apply Rmult_lt_0_compat; [lra | apply pow_lt; lra]. }
  unfold tri_res in K. lra.
Qed.

Ltac lim6 lim :=
  apply at_zero; [exact lim | res6; field |
    apply derivable_continuous_pt; eexists; apply is_derive_Reals;
    res6; auto_derive; [exact I | reflexivity]].

Lemma ord_lower6 (m : nat) (hm : (1<=m)%nat) : plo6 (z m) < E m.
Proof.
  refine (comparison (fun k => plo6 (z k)) E _ E_lim _ m hm).
  - lim6 z_lim.
  - intros n hn. assert (h : 0 < INR n) by (apply lt_0_INR; lia).
    assert (h' : 0 < INR (S n)) by (apply lt_0_INR; lia).
    pose proof (ord_step6 (z n) (Rinv_0_lt_compat _ h)) as k.
    assert (a : z n/(1+z n) = z (S n)).
    { unfold z. rewrite S_INR. field. split; lra. }
    assert (b : 1 + z n = INR (S n)/INR n).
    { unfold z. rewrite S_INR. field. lra. }
    unfold ord_drop in k. rewrite a,b, ln_div in k by assumption.
    unfold E,ordinary,z in *. cbn [har]. lra.
Qed.

Lemma triangle_step6 (n : nat) (hn : (1<=n)%nat) :
  tri6 (u n) - tri6 (u (S n)) < W n - W (S n) <
  tri5 (u n) - tri5 (u (S n)).
Proof.
  assert (h : 0 < INR n) by (apply lt_0_INR; lia).
  assert (h' : 0 < INR (S n)) by (apply lt_0_INR; lia).
  assert (h'' : 0 < INR (S (S n))) by (apply lt_0_INR; lia).
  set (x := z (S n)).
  assert (hx : 0 < x) by (apply Rinv_0_lt_compat; assumption).
  assert (a : 1-x = INR n / INR (S n)).
  { unfold x,z. rewrite S_INR. field. lra. }
  assert (b : 1+x = INR (S (S n))/INR (S n)).
  { unfold x,z. rewrite (S_INR (S n)). field. lra. }
  assert (hx' : x < 1) by (pose proof (Rdiv_lt_0_compat _ _ h h'); lra).
  assert (v : x^2/(1-x) = u n).
  { rewrite a. unfold x,z,u,tt,nt. rewrite mult_INR. field. split; lra. }
  assert (w : x^2/(1+x) = u (S n)).
  { rewrite b. unfold x,z,u,tt,nt. rewrite mult_INR. field. split; lra. }
  assert (d : tri_drop x = W n - W (S n)).
  { unfold tri_drop. rewrite a,b,!ln_div by assumption.
    unfold x,z,W. cbn [har]. field. lra. }
  rewrite <- d, <- v, <- w. split; [apply tri_step6|apply tri_step5]; assumption.
Qed.

Lemma triangle_bounds6 (n : nat) (hn : (1<=n)%nat) : tri6 (u n) < W n < tri5 (u n).
Proof.
  split.
  - refine (comparison (fun m => tri6 (u m)) W _ W_lim
      (fun m hm => proj1 (triangle_step6 m hm)) n hn).
    lim6 u_lim.
  - refine (comparison W (fun m => tri5 (u m)) W_lim _
      (fun m hm => proj2 (triangle_step6 m hm)) n hn).
    lim6 u_lim.
Qed.

Definition lo6 (t : R) :=
  (4620*t^5-462*t^4-704*t^3+759*t^2-768*t-110)/(27720*t^6).
Definition hi6 (t : R) :=
  (60060*t^5-6006*t^4-9152*t^3+9867*t^2-9984*t+24448)/(360360*t^6).
Lemma refined_gap (n : nat) (hn : (1<=n)%nat) :
  lo6 (tt n) < gap n < hi6 (tt n).
Proof.
  assert (hm : (1<=nt n)%nat) by (unfold nt; nia).
  pose proof (ord_lower6 _ hm) as ho.
  pose proof (proj2 (ordinary_bounds _ hm)) as ho'.
  change (plo6 (u n) < E (nt n)) in ho.
  change (E (nt n) < phi4 (u n)) in ho'.
  pose proof (triangle_bounds6 _ hn) as hw.
  pose proof (tt_ge _ hn) as ht.
  assert (hl : lo6 (tt n) = plo6 (u n) - 2 * tri5 (u n)).
  { unfold lo6,u. res6. field. lra. }
  assert (hu : hi6 (tt n) = phi4 (u n) - 2 * tri6 (u n)).
  { unfold hi6,u. res6. field. lra. }
  rewrite (gap_id n hn), hl, hu. lra.
Qed.

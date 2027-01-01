theory Sharp_Systems
  imports Rigid_Systems
begin

section \<open>Separated pairs that contain the splitting vector\<close>

text \<open>A rigid channel is sharp at $x$ if every separated pair contains a multiple of $x$.\<close>

definition sharp :: "('k::finite \<Rightarrow> complex ^ 3 ^ 3) \<Rightarrow> complex ^ 3 \<Rightarrow> bool" where
  "sharp A x \<longleftrightarrow> (\<forall>p q. separated A p q \<longrightarrow> (\<exists>c. p = c *s x) \<or> (\<exists>c. q = c *s x))"

lemma proper_line:
  fixes x :: "complex ^ 3"
  assumes x: "x \<noteq> 0" and Q: "\<And>a b u v. Q u \<Longrightarrow> Q v \<Longrightarrow> Q (a *s u + b *s v)" and p: "cinner x p = 0" "\<not> Q p"
  shows "\<exists>m. cinner m m = 1 \<and> cinner x m = 0 \<and> (\<forall>w. cinner x w = 0 \<longrightarrow> Q w \<longrightarrow> (\<exists>c. w = c *s m))"
proof (cases "\<exists>w. cinner x w = 0 \<and> w \<noteq> 0 \<and> Q w")
  case True
  then obtain w where w: "cinner x w = 0" "w \<noteq> 0" "Q w" by blast
  obtain k :: real where k: "k \<noteq> 0" "cinner (k *\<^sub>R w) (k *\<^sub>R w) = 1" using unit_multiple[OF w(2)] by blast
  let ?m = "of_real k *s w"
  have 1: "cinner ?m ?m = 1" using k(2) by (simp only: vec_scaleR)
  have "\<exists>c. v = c *s ?m" if v: "cinner x v = 0" "Q v" for v
  proof (cases "\<exists>c. v = c *s w")
    case True
    then obtain c where "v = c *s w" by blast
    hence "v = (c / of_real k) *s ?m" using k(1) by (simp add: vec.scale_scale)
    thus ?thesis by blast
  next
    case False
    then obtain b c where "p = b *s w + c *s v" using spanned_by_two[OF x w(1) v(1) p(1) w(2)] by blast
    thus ?thesis using Q[OF w(3) v(2)] p(2) by blast
  qed
  thus ?thesis using 1 w(1) by (intro exI[of _ ?m]) (simp add: cinner_scale_right)
next
  case False
  obtain m where "cinner m m = 1" "cinner x m = 0" using unit_in_plane[OF x] by blast
  moreover have "w = 0 *s m" if "cinner x w = 0" "Q w" for w using False that by auto
  ultimately show ?thesis by blast
qed

lemma outer_nonzero: "outer p q = 0 \<Longrightarrow> q \<noteq> 0 \<Longrightarrow> p = 0" for p q :: "complex ^ 'd::finite"
proof -
  assume z: "outer p q = 0" and q: "q \<noteq> 0"
  have "cinner q q *s p = 0" using arg_cong[OF z, of "\<lambda>M. M *v q"] by (simp add: cinner_outer)
  thus "p = 0" using q by (simp add: cinner_self_zero)
qed

lemma sharp_crossing_line:
  assumes s: "splits A x" and r: "rigid A x" and g: "sharp A x" and p: "pure_image A x x'" and nx: "\<And>c. x' \<noteq> c *s x"
    and ne: "\<exists>M\<in>kraus_space A. \<exists>v. cinner x v = 0 \<and> (\<forall>c. M *v v \<noteq> c *s x)"
  shows "\<exists>m. cinner m m = 1 \<and> cinner x m = 0 \<and> (\<forall>p q. cinner x p = 0 \<longrightarrow> cinner x q = 0 \<longrightarrow> outer x p + outer q x \<in> complement A 2 \<longrightarrow>
    (\<exists>c. p = c *s m) \<and> (\<exists>c. q = c *s m))"
proof -
  note ch = splitsD(1)[OF s] and xx = splitsD(2)[OF s] and x0 = splitsD(4)[OF s]
  obtain T where T: "T \<in> kraus_space A" "T *v x = x'" using pure_active[OF ch p] pure_imageD(3)[OF p] by (metis vec.scale_one)
  have x'0: "x' \<noteq> 0" using pure_imageD(2)[OF p] by auto
  have W1: "outer (M *v x) (N *v v) + outer (M *v w) (N *v x) \<in> complement A 1"
    if "outer x v + outer w x \<in> complement A 2" "M \<in> kraus_space A" "N \<in> kraus_space A" for M N v w
    unfolding crossing_sandwich[symmetric] by (rule kraus_space_image[OF _ that(2,3)]) (use that(1) in \<open>simp add: numeral_2_eq_2\<close>)
  have sx: "\<exists>c. q = c *s x" if "outer x' q \<in> complement A 1" for q
    using g that nx unfolding sharp_def separated_iff by blast
  have kill: "\<exists>c. B *v v = c *s x" if W: "outer x v + outer w x \<in> complement A 2" and B: "B \<in> kraus_space A" "B *v x = 0" for B v w
  proof (rule sx)
    show "outer x' (B *v v) \<in> complement A 1" using W1[OF W T(1) B(1)] unfolding B(2) T(2) by (simp only: outer_zeros add_0_left add_0_right)
  qed
  have sym: "outer x w + outer v x \<in> complement A 2" if "outer x v + outer w x \<in> complement A 2" for v w
    using perp_power_system_adj[OF that] by (simp only: crossing_adj)
  show ?thesis
  proof (cases "\<exists>B\<in>kraus_space A. B *v x = 0 \<and> (\<exists>v. cinner x v = 0 \<and> (\<forall>c. B *v v \<noteq> c *s x))")
    case True
    then obtain B v where B: "B \<in> kraus_space A" "B *v x = 0" and v: "cinner x v = 0" "\<not> (\<exists>c. B *v v = c *s x)" by blast
    have "\<exists>m. cinner m m = 1 \<and> cinner x m = 0 \<and> (\<forall>w. cinner x w = 0 \<longrightarrow> (\<exists>c. B *v w = c *s x) \<longrightarrow> (\<exists>c. w = c *s m))"
    proof (rule proper_line[OF x0 _ v(1), where Q = "\<lambda>w. \<exists>c. B *v w = c *s x"])
      show "\<not> (\<exists>c. B *v v = c *s x)" by (rule v(2))
      fix a b u w assume "\<exists>c. B *v u = c *s x" "\<exists>c. B *v w = c *s x"
      then obtain c d where "B *v u = c *s x" "B *v w = d *s x" by blast
      hence "B *v (a *s u + b *s w) = (a * c + b * d) *s x" by (simp add: matrix_vector_linear vec.scale_scale vec.scale_left_distrib)
      thus "\<exists>c. B *v (a *s u + b *s w) = c *s x" by blast
    qed
    then obtain m where "cinner m m = 1" "cinner x m = 0" "\<And>w. cinner x w = 0 \<Longrightarrow> \<exists>c. B *v w = c *s x \<Longrightarrow> \<exists>c. w = c *s m" by blast
    thus ?thesis using kill[OF _ B] sym by (intro exI[of _ m]) blast
  next
    case False
    hence into: "\<exists>c. B *v v = c *s x" if "B \<in> kraus_space A" "B *v x = 0" "cinner x v = 0" for B v using that by blast
    have split: "M - mscale (cinner x' (M *v x)) T \<in> kraus_space A" "(M - mscale (cinner x' (M *v x)) T) *v x = 0" if M: "M \<in> kraus_space A" for M
      using pure_imageD(3)[OF p M] by (simp_all add: matrix_vector_linear T kraus_space_diff kraus_space_scale M)
    have "\<exists>B\<in>kraus_space A. B *v x = 0 \<and> (\<exists>v. cinner x v = 0 \<and> B *v v \<noteq> 0)"
    proof (rule ccontr)
      assume n: "\<not> ?thesis"
      obtain u where u: "cinner u u = 1" "cinner x u = 0" using unit_in_plane[OF x0] by blast
      obtain w where w: "cinner w w = 1" "cinner x w = 0" "cinner u w = 0" using third_vector[OF xx u(1,2)] by blast
      have im: "M *v v = cinner x' (M *v x) *s (T *v v)" if "M \<in> kraus_space A" "cinner x v = 0" for M v
      proof -
        have "(M - mscale (cinner x' (M *v x)) T) *v v = 0" using n split[OF that(1)] that(2) by blast
        thus ?thesis by (simp add: matrix_vector_linear)
      qed
      have "(\<Sum>i\<in>UNIV. cnj (cinner x' (A i *v x)) * cinner x' (A i *v x)) * cinner (T *v u) (T *v w) = cinner u w"
        unfolding channel_columns[OF ch, of u w, symmetric] sum_distrib_right
        by (intro sum.cong refl, subst im[OF kraus_in_space u(2)], subst im[OF kraus_in_space w(2)]) (simp add: cinner_scale_left cinner_scale_right)
      moreover have "(\<Sum>i\<in>UNIV. cnj (cinner x' (A i *v x)) * cinner x' (A i *v x)) = cinner x x"
      proof -
        have "cnj (cinner x' (A i *v x)) * cinner x' (A i *v x) = cinner (A i *v x) (A i *v x)" for i
          by (subst (3) pure_imageD(3)[OF p kraus_in_space]) (simp add: cinner_scale_right cinner_commute[of "A i *v x"])
        thus ?thesis using channel_columns[OF ch, of x x] by simp
      qed
      ultimately have z: "cinner (T *v u) (T *v w) = 0" using xx w(3) by simp
      have "separated A u w" unfolding separated_def
        by (intro ballI, subst im[OF _ u(2)], assumption, subst im[OF _ w(2)], assumption) (simp add: cinner_scale_left cinner_scale_right z)
      from rigid_separated[OF r this u(2) w(2)] show False using u(1) w(1) by auto
    qed
    then obtain B v c where B: "B \<in> kraus_space A" "B *v x = 0" "cinner x v = 0" "B *v v \<noteq> 0" "B *v v = c *s x" using into by blast
    have xo: "cinner x x' = 0"
    proof -
      have "cinner x' (c *s x) = 0" using separatedD[OF splitsD(3)[OF s B(3)] T(1) B(1)] unfolding T(2) B(5) .
      hence "cinner x' x = 0" using B(4,5) by (auto simp: cinner_scale_right)
      thus ?thesis by (rule cinner_zero_flip)
    qed
    have Tv: "\<exists>c. T *v v = c *s x" if W: "outer x v + outer w x \<in> complement A 2" and o: "cinner x v = 0" for v w
    proof -
      let ?Z = "outer x' (T *v v) + outer (T *v w) x'"
      have Z: "?Z \<in> complement A 1" using W1[OF W T(1) T(1)] unfolding T(2) .
      have "cinner x (?Z *v x) = 0" using xo cinner_zero_flip[OF xo] by (simp add: matrix_vector_linear cinner_outer cinner_plus cinner_scale_right)
      from rigid_crossing(1)[OF s r Z this] have cZ: "?Z \<in> crossing x" .
      let ?q = "T *v v - cinner x (T *v v) *s x"
      have q: "cinner x ?q = 0" by (rule unit_part[OF xx])
      have "cinner x' (T *v v) = 0" using separatedD[OF splitsD(3)[OF s o] T(1) T(1)] unfolding T(2) .
      hence x'q: "cinner x' ?q = 0" using cinner_zero_flip[OF xo] by (simp add: cinner_diff cinner_scale_right)
      have "?Z *v ?q = cinner (T *v v) ?q *s x' + cinner x' ?q *s (T *v w)" by (simp only: matrix_vector_linear(1) cinner_outer)
      hence "cinner x' (?Z *v ?q) = cinner (T *v v) ?q" by (simp only: x'q cinner_plus cinner_scale_right pure_imageD(2)[OF p] mult_zero_left add_0_right mult_1_right)
      hence "cinner (T *v v) ?q = 0" using crossing_entry[OF cZ xo q] by simp
      hence "cinner ?q ?q = 0" using q by (simp only: cinner_diff(1) cinner_scale_left) simp
      hence "T *v v = cinner x (T *v v) *s x" by (simp add: cinner_self_zero)
      thus ?thesis by blast
    qed
    have every: "\<forall>M\<in>kraus_space A. \<exists>c. M *v v = c *s x" if W: "outer x v + outer w x \<in> complement A 2" and o: "cinner x v = 0" for v w
    proof
      fix M assume M: "M \<in> kraus_space A"
      let ?k = "cinner x' (M *v x)"
      obtain c where c: "(M - mscale ?k T) *v v = c *s x" using into[OF split[OF M] o] by blast
      obtain d where d: "T *v v = d *s x" using Tv[OF W o] by blast
      have "M *v v = (M - mscale ?k T) *v v + ?k *s (T *v v)" by (simp add: matrix_vector_linear)
      hence "M *v v = (c + ?k * d) *s x" unfolding c d by (simp add: vec.scale_scale vec.scale_left_distrib)
      thus "\<exists>c. M *v v = c *s x" by blast
    qed
    obtain v where v: "cinner x v = 0" "\<not> (\<forall>M\<in>kraus_space A. \<exists>c. M *v v = c *s x)" using ne by blast
    have "\<exists>m. cinner m m = 1 \<and> cinner x m = 0 \<and> (\<forall>w. cinner x w = 0 \<longrightarrow> (\<forall>M\<in>kraus_space A. \<exists>c. M *v w = c *s x) \<longrightarrow> (\<exists>c. w = c *s m))"
    proof (rule proper_line[OF x0 _ v(1), where Q = "\<lambda>w. \<forall>M\<in>kraus_space A. \<exists>c. M *v w = c *s x"])
      show "\<not> (\<forall>M\<in>kraus_space A. \<exists>c. M *v v = c *s x)" by (rule v(2))
      fix a b u w assume h: "\<forall>M\<in>kraus_space A. \<exists>c. M *v u = c *s x" "\<forall>M\<in>kraus_space A. \<exists>c. M *v w = c *s x"
      show "\<forall>M\<in>kraus_space A. \<exists>c. M *v (a *s u + b *s w) = c *s x"
      proof
        fix M assume M: "M \<in> kraus_space A"
        obtain c d where "M *v u = c *s x" "M *v w = d *s x" using h M by blast
        hence "M *v (a *s u + b *s w) = (a * c + b * d) *s x" by (simp add: matrix_vector_linear vec.scale_scale vec.scale_left_distrib)
        thus "\<exists>c. M *v (a *s u + b *s w) = c *s x" by blast
      qed
    qed
    then obtain m where "cinner m m = 1" "cinner x m = 0" "\<And>w. cinner x w = 0 \<Longrightarrow> \<forall>M\<in>kraus_space A. \<exists>c. M *v w = c *s x \<Longrightarrow> \<exists>c. w = c *s m" by blast
    thus ?thesis using every sym by (intro exI[of _ m]) blast
  qed
qed

end

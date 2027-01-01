theory Equal_Functionals
  imports Sharp_Powers
begin

section \<open>Two orthogonal vectors with the same functional\<close>

text \<open>If a rigid channel is not sharp at $x$, then there is a unit vector $u\perp x$ with $xx^*-uu^*\in N_1$.\<close>

lemma not_sharp:
  fixes A :: "'k::finite \<Rightarrow> complex ^ 3 ^ 3"
  assumes s: "splits A x" and r: "rigid A x" and g: "\<not> sharp A x"
  shows "\<exists>u. cinner u u = 1 \<and> cinner x u = 0 \<and> outer x x - outer u u \<in> complement A 1"
proof -
  note ch = splitsD(1)[OF s] and xx = splitsD(2)[OF s]
  obtain p q where pq: "separated A p q" "\<And>c. p \<noteq> c *s x" "\<And>c. q \<noteq> c *s x" using g unfolding sharp_def by blast
  let ?kp = "cinner x p" and ?kq = "cinner x q"
  let ?p = "p - ?kp *s x" and ?q = "q - ?kq *s x"
  have o: "cinner x ?p = 0" "cinner x ?q = 0" by (rule unit_part[OF xx])+
  have n: "?p \<noteq> 0" "?q \<noteq> 0" using pq(2)[of ?kp] pq(3)[of ?kq] by simp_all
  have Z: "outer p q \<in> complement A 1" using pq(1) unfolding separated_iff .
  have part: "cinner ?p p = cinner ?p ?p" "cinner q ?q = cinner ?q ?q"
  proof -
    have "cinner ?p ?p = cinner ?p p - ?kp * cinner ?p x" by (simp only: cinner_diff(2) cinner_scale_right)
    thus "cinner ?p p = cinner ?p ?p" using cinner_zero_flip[OF o(1)] by simp
    have "cinner ?q ?q = cinner q ?q - cnj ?kq * cinner x ?q" by (simp only: cinner_diff(1)[of q] cinner_scale_left)
    thus "cinner q ?q = cinner ?q ?q" unfolding o(2) by simp
  qed
  have "?kp * cnj ?kq \<noteq> 0"
  proof
    assume h: "?kp * cnj ?kq = 0"
    have "cinner x (outer p q *v x) = 0" using h by (simp add: cinner_outer cinner_scale_right cinner_commute[of q x] mult.commute)
    from crossing_entry[OF rigid_crossing(1)[OF s r Z this] o] have "cinner q ?q * cinner ?p p = 0" by (simp add: cinner_outer cinner_scale_right)
    thus False using n unfolding part by (simp add: cinner_self_zero)
  qed
  hence pq0: "?kp \<noteq> 0" "?kq \<noteq> 0" by auto
  define a b where "a = (1 / ?kp) *s ?p" and "b = (1 / ?kq) *s ?q"
  have ab: "cinner x a = 0" "cinner x b = 0" "b \<noteq> 0"
  proof -
    show "cinner x a = 0" "cinner x b = 0" unfolding a_def b_def cinner_scale_right o by simp_all
    show "b \<noteq> 0" unfolding b_def vec.scale_eq_0_iff using n(2) pq0(2) by simp
  qed
  have "x + a = (1 / ?kp) *s p" "x + b = (1 / ?kq) *s q" unfolding a_def b_def using pq0 by (simp_all add: vec_eq_iff field_simps)
  hence sab: "separated A (x + a) (x + b)" using separated_scale[of "1 / ?kp" "1 / ?kq" A p q] pq(1) pq0 by simp
  have ax: "cinner a x = 0" "cinner b x = 0" using ab cinner_zero_flip by blast+
  have "1 + cinner a b = 0" using separated_orthogonal[OF ch sab] by (simp add: cinner_plus xx ab ax)
  hence m1: "cinner a b = -1" by (simp add: eq_neg_iff_add_eq_0 add.commute)
  let ?D = "outer (x + a) (x + b) - outer (x + b) (x + a)"
  have D: "?D \<in> complement A 1" by (rule mspace.subspace_diff[OF subspace_perp]) (use sab separated_sym[OF sab] in \<open>simp_all only: separated_iff\<close>)
  have "cinner x (?D *v x) = 0" by (simp add: matrix_vector_linear cinner_outer cinner_diff cinner_plus cinner_scale_right xx ab ax)
  note cD = rigid_crossing(1)[OF s r D this]
  have bb: "cinner b b \<noteq> 0" using ab(3) by (simp add: cinner_self_zero)
  have "a + (1 / cinner b b) *s b = 0"
  proof -
    let ?v = "a + (1 / cinner b b) *s b"
    have v: "cinner x ?v = 0" by (simp add: cinner_plus cinner_scale_right ab)
    have "cinner ?v (?D *v b) = 0" by (rule crossing_entry[OF cD v ab(2)])
    moreover have "?D *v b = cinner b b *s (x + a) + (x + b)" by (simp add: matrix_vector_linear cinner_outer cinner_plus ab m1)
    moreover have "cinner ?v x = 0" by (rule cinner_zero_flip[OF v])
    ultimately have "cinner b b * cinner ?v a + cinner ?v b = 0" by (simp add: cinner_plus(2) cinner_scale_right)
    hence "cinner b b * (cinner ?v a + (1 / cinner b b) * cinner ?v b) = 0" using bb by (simp add: distrib_left)
    hence "cinner ?v a + (1 / cinner b b) * cinner ?v b = 0" using bb by (metis mult_eq_0_iff)
    hence "cinner ?v ?v = 0" by (simp only: cinner_plus(2) cinner_scale_right)
    thus ?thesis by (simp add: cinner_self_zero)
  qed
  hence ab': "a = - (1 / cinner b b) *s b" by (simp add: add_eq_0_iff2)
  obtain k :: real where k: "k \<noteq> 0" "cinner (k *\<^sub>R b) (k *\<^sub>R b) = 1" using unit_multiple[OF ab(3)] by blast
  define u where "u = of_real k *s b"
  have uu: "cinner u u = 1" using k(2) unfolding u_def by (simp only: vec_scaleR)
  have kk: "of_real k * of_real k * cinner b b = 1" using uu unfolding u_def by (simp add: cinner_scale_left cinner_scale_right mult.assoc)
  have "1 / cinner b b = of_real k * of_real k" using kk bb by (simp add: field_simps)
  hence au: "outer a b = - outer u u" unfolding ab' u_def by (simp add: outer_def vec_eq_iff mult_ac)
  have xu: "cinner x u = 0" unfolding u_def cinner_scale_right ab(2) by simp
  have "outer (x + a) (x + b) - (outer x b + outer a x) = outer x x - outer u u" using au by (simp add: outer_sums)
  moreover have "outer (x + a) (x + b) - (outer x b + outer a x) \<in> complement A 1"
    by (rule mspace.subspace_diff[OF subspace_perp]) (use sab crossing_in_first[OF s] crossingI[OF ab(2,1)] in \<open>auto simp only: separated_iff\<close>)
  ultimately show ?thesis using uu xu by metis
qed

lemma cinner_adj_right: "cinner a (adj M *v b) = cinner (M *v a) b" for M :: "complex ^ 'd::finite ^ 'd"
  by (metis cinner_adj_left cinner_commute)

lemma sum_cnj_zero: "z * cnj z + w * cnj w = 0 \<Longrightarrow> z = 0 \<and> w = 0" for z w :: complex
  unfolding complex_norm_square[symmetric] of_real_add[symmetric] of_real_eq_0_iff by (simp add: sum_power2_eq_zero_iff)

lemma invariant_set:
  assumes "\<And>Y. Y \<in> S \<Longrightarrow> trace Y = 0" and "\<And>Y i j. Y \<in> S \<Longrightarrow> A i ** Y ** adj (A j) \<in> S"
  shows "S \<subseteq> complement A k"
proof (induction k)
  case 0 thus ?case using assms(1) by (auto simp: complement_trace simp del: power_system.simps)
next
  case (Suc k) thus ?case using assms(2) unfolding perp_power_system_Suc subset_iff by blast
qed

theorem equal_functionals:
  fixes A :: "'k::finite \<Rightarrow> complex ^ 3 ^ 3"
  assumes s: "splits A x" and rg: "rigid A x" and p: "pure_image A x x'" and nx: "\<And>c. x' \<noteq> c *s x"
    and ne: "\<exists>M\<in>kraus_space A. \<exists>v. cinner x v = 0 \<and> (\<forall>c. M *v v \<noteq> c *s x)"
    and uu: "cinner u u = 1" "cinner x u = 0" "outer x x - outer u u \<in> complement A 1"
    and d: "2 \<le> mspace.dim (complement A 3)"
  shows "complement A 2 = complement A 1 \<or> complement A 3 = complement A 2"
proof -
  note ch = splitsD(1)[OF s] and xx = splitsD(2)[OF s] and x0 = splitsD(4)[OF s]
  note small = small_dimension_end[OF ch d]
  have sub: "complement A 2 \<subseteq> complement A 1" by (rule complement_decreasing[OF ch]) simp
  define c where "c M = cinner x' (M *v x)" for M
  have Mx: "M *v x = c M *s x'" if "M \<in> kraus_space A" for M unfolding c_def by (rule pure_imageD(3)[OF p that])
  obtain T where T: "T \<in> kraus_space A" "c T = 1" using pure_active[OF ch p] unfolding c_def by blast
  have gr: "cinner (N *v x) (M *v x) = cinner (N *v u) (M *v u)" if "M \<in> kraus_space A" "N \<in> kraus_space A" for M N
  proof -
    have "trace (M ** (outer x x - outer u u) ** adj N) = 0" using uu(3) that unfolding first_complement by blast
    thus ?thesis by (simp add: trace_outer_diff)
  qed
  obtain u1 where Mu: "\<And>M. M \<in> kraus_space A \<Longrightarrow> M *v u = c M *s u1"
    using isometry_linear_part[OF p ch, of u] gr unfolding c_def by metis
  have x'x': "cinner x' x' = 1" by (rule pure_imageD(2)[OF p])
  have u1: "cinner u1 u1 = 1" using gr[OF T(1) T(1)] by (simp add: Mx[OF T(1)] Mu[OF T(1)] T(2) x'x')
  have x'u1: "cinner x' u1 = 0" using separatedD[OF splitsD(3)[OF s uu(2)] T(1) T(1)] by (simp add: Mx[OF T(1)] Mu[OF T(1)] T(2))
  have u1x': "cinner u1 x' = 0" by (rule cinner_zero_flip[OF x'u1])
  obtain r where r: "cinner r r = 1" "cinner x r = 0" "cinner u r = 0" and e: "\<And>v. v = cinner x v *s x + cinner u v *s u + cinner r v *s r"
    using third_vector[OF xx uu(1,2)] by blast
  have f: "cinner u x = 0" "cinner r x = 0" "cinner r u = 0" using uu(2) r(2,3) cinner_zero_flip by blast+
  obtain v1 where v1: "cinner v1 v1 = 1" "cinner x' v1 = 0" "cinner u1 v1 = 0" and e1: "\<And>v. v = cinner x' v *s x' + cinner u1 v *s u1 + cinner v1 v *s v1"
    using third_vector[OF x'x' u1 x'u1] by blast
  have f1: "cinner v1 x' = 0" "cinner v1 u1 = 0" using v1 cinner_zero_flip by blast+
  define g where "g M = cinner u1 (M *v r)" for M
  define h where "h M = cinner v1 (M *v r)" for M
  have Mr: "M *v r = g M *s u1 + h M *s v1" if M: "M \<in> kraus_space A" for M
  proof -
    have "cinner x' (M *v r) = 0" using splitsD(3)[OF s r(2)] M unfolding separated_images[OF ch p] by blast
    thus ?thesis using e1[of "M *v r"] unfolding g_def h_def by simp
  qed
  have lin: "c (M + N) = c M + c N" "c (mscale k M) = k * c M" "g (M + N) = g M + g N" "g (mscale k M) = k * g M" for M N k
    unfolding c_def g_def by (simp_all add: image_functional)
  have cc: "(\<Sum>i\<in>UNIV. cnj (c (A i)) * c (A i)) = 1" unfolding xx[symmetric] channel_columns[OF ch, of x x, symmetric]
    by (intro sum.cong refl) (simp add: Mx[OF kraus_in_space] cinner_scale_left cinner_scale_right x'x')
  have cg: "(\<Sum>i\<in>UNIV. cnj (c (A i)) * g (A i)) = 0" unfolding r(3)[symmetric] channel_columns[OF ch, of u r, symmetric]
    by (intro sum.cong refl) (simp add: Mu[OF kraus_in_space] Mr[OF kraus_in_space] cinner_plus cinner_scale_left cinner_scale_right u1 v1)
  have n0: "r \<noteq> 0" "u \<noteq> 0" using r(1) uu(1) by auto
  obtain M1 where M1: "M1 \<in> kraus_space A" "g M1 = 1" "c M1 = 0"
  proof -
    consider M where "M \<in> kraus_space A" "g M = 1" "c M = 0" | k where "\<forall>M\<in>kraus_space A. g M = k * c M"
      using functional_split[OF subspace_kraus_space, of g c A] lin by blast
    thus ?thesis
    proof cases
      case 2
      have "k * (\<Sum>i\<in>UNIV. cnj (c (A i)) * c (A i)) = 0" unfolding cg[symmetric] sum_distrib_left
        by (intro sum.cong refl) (simp add: bspec[OF 2 kraus_in_space])
      hence "g M = 0" if "M \<in> kraus_space A" for M using cc 2 that by simp
      hence "separated A u r" unfolding separated_def by (simp add: Mu Mr cinner_plus cinner_scale_left cinner_scale_right v1)
      from rigid_separated[OF rg this uu(2) r(2)] show ?thesis using n0 by blast
    qed (use that in blast)
  qed
  obtain M0 where M0: "M0 \<in> kraus_space A" "c M0 = 1" "g M0 = 0"
  proof -
    consider M where "M \<in> kraus_space A" "c M = 1" "g M = 0" | k where "\<forall>M\<in>kraus_space A. c M = k * g M"
      using functional_split[OF subspace_kraus_space, of c g A] lin by blast
    thus ?thesis
    proof cases
      case 2
      have "k = 0" using bspec[OF 2 M1(1)] M1(2,3) by simp
      thus ?thesis using bspec[OF 2 T(1)] T(2) by simp
    qed (use that in blast)
  qed
  have entries: "cinner u (Z *v r) = 0" "cinner r (Z *v r) = 0" "cinner r (Z *v u) = 0" if Z: "Z \<in> complement A 1" for Z
  proof -
    let ?k = "cinner x (Z *v x)"
    let ?Y = "Z - mscale ?k (outer x x - outer u u)"
    have Y: "?Y \<in> complement A 1" by (rule mspace.subspace_diff[OF subspace_perp Z mspace.subspace_scale[OF subspace_perp uu(3)]])
    have "cinner x (?Y *v x) = 0" by (simp add: matrix_vector_linear cinner_outer cinner_diff cinner_scale_right xx f uu(2))
    from crossing_entry[OF rigid_crossing(1)[OF s rg Y this]] have "cinner v (?Y *v w) = 0" if "cinner x v = 0" "cinner x w = 0" for v w using that by blast
    from this[OF uu(2) r(2)] this[OF r(2) r(2)] this[OF r(2) uu(2)]
    show "cinner u (Z *v r) = 0" "cinner r (Z *v r) = 0" "cinner r (Z *v u) = 0"
      by (simp_all add: matrix_vector_linear cinner_outer cinner_diff cinner_plus cinner_scale_right r f uu(2))
  qed
  have crit: "Z \<in> complement A 1" if Z: "trace Z = 0" "cinner u (Z *v r) = 0" "cinner r (Z *v r) = 0" "cinner r (Z *v u) = 0" for Z
  proof -
    have "trace (mat 1 ** Z ** adj (mat 1)) = 0" using Z(1) by simp
    hence "cinner x (Z *v x) + cinner u (Z *v u) = 0" unfolding trace_coordinates[OF e] by (simp add: xx uu(1,2) r f Z)
    hence uZ: "cinner u (Z *v u) = - cinner x (Z *v x)" by (simp add: add_eq_0_iff)
    let ?a = "cnj (cinner x (Z *v u)) *s u + cnj (cinner x (Z *v r)) *s r" and ?b = "cinner u (Z *v x) *s u + cinner r (Z *v x) *s r"
    have "outer x ?a + outer ?b x \<in> complement A 1"
      using crossing_in_first[OF s] by (rule subsetD) (rule crossingI, simp_all add: cinner_plus cinner_scale_right uu(2) r(2))
    from mspace.subspace_add[OF subspace_perp mspace.subspace_scale[OF subspace_perp uu(3), of "cinner x (Z *v x)"] this]
    have "mscale (cinner x (Z *v x)) (outer x x - outer u u) + (outer x ?a + outer ?b x) \<in> complement A 1" .
    also have "mscale (cinner x (Z *v x)) (outer x x - outer u u) + (outer x ?a + outer ?b x) = Z"
      by (rule sym, rule trans[OF matrix_coordinates[OF e, of Z]]) (simp add: Z uZ outer_def vec_eq_iff algebra_simps)
    finally show ?thesis .
  qed
  have Zr: "Z *v r = cinner x (Z *v r) *s x" if Z: "Z \<in> complement A 1" for Z using e[of "Z *v r"] entries[OF Z] by simp
  have Zr': "adj Z *v r = cinner x (adj Z *v r) *s x" if Z: "Z \<in> complement A 1" for Z by (rule Zr[OF perp_power_system_adj[OF Z]])
  have two1: "M ** W ** adj N \<in> complement A 1" if "W \<in> complement A 2" "M \<in> kraus_space A" "N \<in> kraus_space A" for M N W
    by (rule kraus_space_image[OF _ that(2,3)]) (use that(1) in \<open>simp add: numeral_2_eq_2\<close>)
  define \<Phi> where "\<Phi> W = M0 ** W ** adj M0" for W
  have coords: "W = mscale (cinner x (W *v x)) (outer x x - outer u u) + mscale (cinner x (W *v u)) (outer x u) + mscale (cinner x (W *v r)) (outer x r)
      + mscale (cinner u (W *v x)) (outer u x) + mscale (cinner r (W *v x)) (outer r x)" if W: "W \<in> complement A 1" for W
  proof -
    have "trace (mat 1 ** W ** adj (mat 1)) = 0" using complement_traceless[OF ch W] by simp
    hence "cinner x (W *v x) + cinner u (W *v u) = 0" unfolding trace_coordinates[OF e] by (simp add: xx uu(1,2) r f entries[OF W])
    hence uW: "cinner u (W *v u) = - cinner x (W *v x)" by (simp add: add_eq_0_iff)
    show ?thesis by (subst (1) matrix_coordinates[OF e, of W]) (simp add: entries[OF W] uW vec_eq_iff algebra_simps)
  qed
  have M0i: "M0 *v x = x'" "M0 *v u = u1" "M0 *v r = h M0 *s v1" using Mx Mu Mr M0 by simp_all
  have \<Phi>W: "\<Phi> W = mscale (cinner x (W *v x)) (outer x' x' - outer u1 u1) + mscale (cinner x (W *v u)) (outer x' u1) + mscale (cinner x (W *v r) * cnj (h M0)) (outer x' v1)
      + mscale (cinner u (W *v x)) (outer u1 x') + mscale (cinner r (W *v x) * h M0) (outer v1 x')" if W: "W \<in> complement A 1" for W
    unfolding \<Phi>_def by (subst coords[OF W]) (simp only: mult_add mult_diff mult_mscale sandwich_outer M0i outer_scales mspace.scale_scale mult_ac)
  have \<Phi>r: "\<Phi> W *v r = (cinner x (W *v x) * cinner x' r + cinner x (W *v u) * cinner u1 r + cinner x (W *v r) * cnj (h M0) * cinner v1 r) *s x'
      + (cinner u (W *v x) * cinner x' r - cinner x (W *v x) * cinner u1 r) *s u1 + (cinner r (W *v x) * h M0 * cinner x' r) *s v1" if W: "W \<in> complement A 1" for W
    unfolding \<Phi>W[OF W] by (simp add: matrix_vector_linear cinner_outer vec_eq_iff algebra_simps)
  have \<Phi>r': "adj (\<Phi> W) = \<Phi> (adj W)" for W unfolding \<Phi>_def by (simp add: adj_mult matrix_mul_assoc)
  have aW: "cinner x (adj W *v x) = cnj (cinner x (W *v x))" "cinner x (adj W *v u) = cnj (cinner u (W *v x))" "cinner x (adj W *v r) = cnj (cinner r (W *v x))"
    "cinner u (adj W *v x) = cnj (cinner x (W *v u))" "cinner r (adj W *v x) = cnj (cinner x (W *v r))" for W
    by (metis cinner_adj_left cinner_commute)+
  have \<Phi>1: "\<Phi> W \<in> complement A 1" if "W \<in> complement A 2" for W unfolding \<Phi>_def by (rule two1[OF that M0(1) M0(1)])
  have line: "cinner v (\<Phi> W *v r) = 0" if "W \<in> complement A 2" "cinner v x = 0" for v W
    by (subst Zr[OF \<Phi>1[OF that(1)]]) (simp add: cinner_scale_right that(2))
  show ?thesis
  proof (cases "\<exists>W\<in>complement A 2. cinner x (W *v r) \<noteq> 0")
    case none: False
    have no: "cinner x (W *v r) = 0" "cinner r (W *v x) = 0" if "W \<in> complement A 2" for W
    proof -
      show "cinner x (W *v r) = 0" using none that by blast
      have "cinner x (adj W *v r) = 0" using none perp_power_system_adj[OF that] by blast
      thus "cinner r (W *v x) = 0" unfolding aW by simp
    qed
    show ?thesis
    proof (cases "cinner x' r = 0 \<and> cinner u1 r = 0")
      case True
      let ?S = "{Y. Y *v r = 0 \<and> adj Y *v r = 0 \<and> Y \<in> complement A 1}"
      have stay: "\<exists>k. adj (A j) *v r = k *s r" for j
      proof -
        have "cinner x (adj (A j) *v r) = 0" "cinner u (adj (A j) *v r) = 0"
          unfolding cinner_adj_right Mx[OF kraus_in_space] Mu[OF kraus_in_space] using True by (simp_all add: cinner_scale_left)
        thus ?thesis using e[of "adj (A j) *v r"] by (metis add_0 vec.scale_zero_left)
      qed
      have "?S \<subseteq> complement A 3"
      proof (rule invariant_set)
        fix Y i j assume "Y \<in> ?S"
        hence Y: "Y *v r = 0" "adj Y *v r = 0" "Y \<in> complement A 1" by simp_all
        show "trace Y = 0" by (rule complement_traceless[OF ch Y(3)])
        let ?Z = "A i ** Y ** adj (A j)"
        have 1: "?Z *v r = 0" using stay[of j] Y(1) by (auto simp: matrix_vector_mul_assoc[symmetric] matrix_vector_linear)
        have 2: "adj ?Z *v r = 0" using stay[of i] Y(2) by (auto simp: adj_mult matrix_vector_mul_assoc[symmetric] matrix_vector_linear)
        have "trace ?Z = 0" using Y(3) kraus_in_space unfolding first_complement by blast
        moreover have "cinner r (?Z *v u) = 0" using 2 cinner_adj_left[of ?Z r u] by simp
        ultimately have "?Z \<in> complement A 1" using crit 1 by simp
        thus "?Z \<in> ?S" using 1 2 by blast
      qed
      moreover have "complement A 2 \<subseteq> ?S"
      proof
        fix W assume W: "W \<in> complement A 2"
        have W1: "W \<in> complement A 1" using W sub by blast
        have "W *v r = 0" using Zr[OF W1] no(1)[OF W] by simp
        moreover have "adj W *v r = 0" using Zr'[OF W1] no(2)[OF W] by (simp add: aW)
        ultimately show "W \<in> ?S" using W1 by blast
      qed
      ultimately show ?thesis using complement_decreasing[OF ch, of 2 3] by auto
    next
      case False
      have "mspace.dim (complement A 2) \<le> 2"
      proof (rule dim_two_functionals[OF subspace_perp, where f = "\<lambda>W. cinner x (\<Phi> W *v r)" and g = "\<lambda>W. cinner r (\<Phi> W *v x)"])
        fix W assume W: "W \<in> complement A 2" and z: "cinner x (\<Phi> W *v r) = 0" "cinner r (\<Phi> W *v x) = 0"
        have W1: "W \<in> complement A 1" using W sub by blast
        have W1': "adj W \<in> complement A 1" by (rule perp_power_system_adj[OF W1])
        let ?s = "cinner x (W *v x)" and ?a = "cinner x (W *v u)" and ?a' = "cinner u (W *v x)"
        have 1: "\<Phi> W *v r = 0" using Zr[OF \<Phi>1[OF W]] z(1) by simp
        have 2: "\<Phi> (adj W) *v r = 0" using Zr'[OF \<Phi>1[OF W]] z(2) aW(3)[of "\<Phi> W"] unfolding \<Phi>r' by simp
        let ?X = "cinner x' r" and ?U = "cinner u1 r"
        have "cinner x' (\<Phi> W *v r) = ?s * ?X + ?a * ?U" "cinner u1 (\<Phi> W *v r) = ?a' * ?X - ?s * ?U"
          unfolding \<Phi>r[OF W1] no[OF W] by (simp_all add: cinner_plus cinner_diff cinner_scale_right x'x' u1 x'u1 u1x')
        hence q1: "?s * ?X + ?a * ?U = 0" "?a' * ?X - ?s * ?U = 0" unfolding 1 by simp_all
        have "cinner x' (\<Phi> (adj W) *v r) = cnj ?s * ?X + cnj ?a' * ?U" "cinner u1 (\<Phi> (adj W) *v r) = cnj ?a * ?X - cnj ?s * ?U"
          unfolding \<Phi>r[OF W1'] aW no[OF W] by (simp_all add: cinner_plus cinner_diff cinner_scale_right x'x' u1 x'u1 u1x')
        hence q2: "cnj ?s * ?X + cnj ?a' * ?U = 0" "cnj ?a * ?X - cnj ?s * ?U = 0" unfolding 2 by simp_all
        have q3: "?s * cnj ?X + ?a' * cnj ?U = 0" "?a * cnj ?X - ?s * cnj ?U = 0" using arg_cong[OF q2(1), of cnj] arg_cong[OF q2(2), of cnj] by simp_all
        have pos: "?X * cnj ?X + ?U * cnj ?U \<noteq> 0" using sum_cnj_zero[of ?X ?U] False by blast
        have "?s * (?X * cnj ?X + ?U * cnj ?U) = (?s * ?X + ?a * ?U) * cnj ?X - ?U * (?a * cnj ?X - ?s * cnj ?U)" by (simp add: algebra_simps)
        hence s0: "?s = 0" using q1(1) q3(2) pos by simp
        have a0: "?a = 0" "?a' = 0" using q1 q3 s0 False by auto
        show "W = 0" by (subst coords[OF W1]) (simp add: s0 a0 no[OF W])
      qed (simp_all add: \<Phi>_def mult_add mult_mscale image_functional)
      from small[OF this] show ?thesis ..
    qed
  next
    case True
    then obtain W0 where W0: "W0 \<in> complement A 2" "cinner x (W0 *v r) \<noteq> 0" by blast
    have W01: "W0 \<in> complement A 1" using W0(1) sub by blast
    let ?b0 = "cinner x (W0 *v r)"
    have hit: "outer x' (M *v r) \<in> complement A 1" if M: "M \<in> kraus_space A" "c M = 0" for M
    proof -
      have z: "M *v x = 0" "M *v u = 0" using Mx[OF M(1)] Mu[OF M(1)] M(2) by simp_all
      have "M0 ** W0 ** adj M = mscale ?b0 (outer x' (M *v r))"
        by (subst coords[OF W01]) (simp add: mult_add mult_diff mult_mscale sandwich_outer z outer_zeros M0i)
      hence "mscale ?b0 (outer x' (M *v r)) \<in> complement A 1" using two1[OF W0(1) M0(1) M(1)] by simp
      from mspace.subspace_scale[OF subspace_perp this, of "1 / ?b0"] show ?thesis using W0(2) by (simp add: mspace.scale_scale)
    qed
    have hitD: "cinner w r * cinner u x' = 0" "cinner w r * cinner r x' = 0" "cinner w u * cinner r x' = 0" if "outer x' w \<in> complement A 1" for w
      using entries[OF that] by (simp_all add: cinner_outer cinner_scale_right)
    have t1: "M1 *v r = u1 + h M1 *s v1" using Mr[OF M1(1)] M1(2) by simp
    note h1 = hitD[OF hit[OF M1(1,3)]]
    have t10: "M1 *v r \<noteq> 0"
    proof
      assume z: "M1 *v r = 0"
      have "cinner u1 (M1 *v r) = 1" unfolding t1 by (simp add: cinner_plus cinner_scale_right u1 v1)
      thus False unfolding z by simp
    qed
    have only: "M *v r = c M *s (M0 *v r) + g M *s (M1 *v r)" if M: "M \<in> kraus_space A" for M
    proof -
      let ?N = "M - mscale (c M) M0 - mscale (g M) M1"
      have N: "?N \<in> kraus_space A" by (intro kraus_space_diff kraus_space_scale M M0(1) M1(1))
      have cN: "c ?N = 0" and gN: "g ?N = 0" unfolding c_def g_def
        by (simp_all add: matrix_vector_linear cinner_diff cinner_scale_right c_def[symmetric] g_def[symmetric] M0 M1)
      have Nr: "?N *v r = h ?N *s v1" using Mr[OF N] gN by simp
      have "h ?N = 0"
      proof (rule ccontr)
        assume hn: "h ?N \<noteq> 0"
        note h2 = hitD[OF hit[OF N cN], unfolded Nr cinner_scale_left]
        have v: "cinner v1 r * cinner u x' = 0" "cinner v1 r * cinner r x' = 0" "cinner v1 u * cinner r x' = 0" using h2 hn by simp_all
        have w: "cinner u1 r * cinner u x' = 0" "cinner u1 r * cinner r x' = 0" "cinner u1 u * cinner r x' = 0"
          using h1 v unfolding t1 by (auto simp: cinner_plus cinner_scale_left distrib_right)
        show False
        proof (cases "cinner r x' = 0")
          case True
          have "cinner u x' \<noteq> 0"
          proof
            assume "cinner u x' = 0"
            hence "x' = cinner x x' *s x" using e[of x'] True by simp
            thus False using nx by blast
          qed
          hence "cinner v1 r = 0" "cinner u1 r = 0" using v(1) w(1) by simp_all
          hence "r = 0" using e1[of r] cinner_zero_flip[OF True] by simp
          thus False using n0 by blast
        next
          case False
          hence "cinner r v1 = 0" "cinner u v1 = 0" "cinner r u1 = 0" "cinner u u1 = 0" using v w cinner_zero_flip by (metis mult_eq_0_iff)+
          hence vx: "v1 = cinner x v1 *s x" "u1 = cinner x u1 *s x" using e[of v1] e[of u1] by simp_all
          have "cinner u1 v1 = cnj (cinner x u1) * cinner x v1" by (subst vx(1), subst vx(2)) (simp add: cinner_scale_left cinner_scale_right xx)
          hence "cinner x u1 = 0 \<or> cinner x v1 = 0" using v1(3) by simp
          hence "u1 = 0 \<or> v1 = 0" using vx by (metis vec.scale_zero_left)
          thus False using u1 v1(1) by auto
        qed
      qed
      hence "?N *v r = 0" using Nr by simp
      thus ?thesis by (simp add: matrix_vector_linear diff_eq_eq add.commute)
    qed
    have reduce: "complement A 2 = complement A 1 \<or> complement A 3 = complement A 2" if h: "\<And>W. W \<in> complement A 2 \<Longrightarrow> cinner x (W *v r) = 0 \<Longrightarrow> cinner r (W *v x) = 0 \<Longrightarrow>
        cinner x (W *v x) = 0 \<and> cinner x (W *v u) = 0 \<and> cinner u (W *v x) = 0"
    proof -
      have "mspace.dim (complement A 2) \<le> 2"
      proof (rule dim_two_functionals[OF subspace_perp, where f = "\<lambda>W. cinner x (W *v r)" and g = "\<lambda>W. cinner r (W *v x)"])
        fix W assume W: "W \<in> complement A 2" "cinner x (W *v r) = 0" "cinner r (W *v x) = 0"
        have W1: "W \<in> complement A 1" using W(1) sub by blast
        show "W = 0" by (subst coords[OF W1]) (simp add: h[OF W] W(2,3))
      qed (simp_all add: image_functional)
      from small[OF this] show ?thesis ..
    qed
    show ?thesis
    proof (cases "cinner r x' = 0")
      case rx: True
      have x'r: "cinner x' r = 0" by (rule cinner_zero_flip[OF rx])
      have ux: "cinner u x' \<noteq> 0"
      proof
        assume "cinner u x' = 0"
        hence "x' = cinner x x' *s x" using e[of x'] rx by simp
        thus False using nx by blast
      qed
      show ?thesis
      proof (cases "cinner u1 r = 0")
        case True
        have rv: "r = cinner v1 r *s v1" using e1[of r] x'r True by simp
        hence vr: "cinner v1 r \<noteq> 0" using n0 by (metis vec.scale_zero_left)
        have "cinner u x' * (?b0 * cnj (h M0) * cinner v1 r) = 0"
          using entries(1)[OF \<Phi>1[OF W0(1)]] unfolding \<Phi>r[OF W01] x'r True by (simp add: cinner_scale_right mult_ac)
        hence h0: "h M0 = 0" using ux vr W0(2) by simp
        have "cinner (M1 *v r) r = 0" using h1(1) ux by simp
        hence "cnj (h M1) * cinner v1 r = 0" unfolding t1 by (simp add: cinner_plus cinner_scale_left True)
        hence h1': "h M1 = 0" using vr by simp
        have im: "M *v r = g M *s u1" if "M \<in> kraus_space A" for M using only[OF that] unfolding M0i t1 h0 h1' by simp
        have stay: "adj (A j) *v r = 0" for j
        proof -
          have "cinner x (adj (A j) *v r) = 0" "cinner u (adj (A j) *v r) = 0" "cinner r (adj (A j) *v r) = 0"
            unfolding cinner_adj_right Mx[OF kraus_in_space] Mu[OF kraus_in_space] im[OF kraus_in_space] using True x'r by (simp_all add: cinner_scale_left)
          thus ?thesis using e[of "adj (A j) *v r"] by simp
        qed
        have "complement A 1 \<subseteq> complement A 2"
        proof
          fix W assume W: "W \<in> complement A 1"
          have "A i ** W ** adj (A j) \<in> complement A 1" for i j
          proof (rule crit)
            show "trace (A i ** W ** adj (A j)) = 0" using W kraus_in_space unfolding first_complement by blast
            have 1: "(A i ** W ** adj (A j)) *v r = 0" by (simp add: matrix_vector_mul_assoc[symmetric] stay)
            have "adj (A i ** W ** adj (A j)) *v r = 0" by (simp add: adj_mult matrix_vector_mul_assoc[symmetric] stay)
            thus "cinner r ((A i ** W ** adj (A j)) *v u) = 0" using cinner_adj_left[of "A i ** W ** adj (A j)" r u] by simp
            show "cinner u ((A i ** W ** adj (A j)) *v r) = 0" "cinner r ((A i ** W ** adj (A j)) *v r) = 0" unfolding 1 by simp_all
          qed
          hence "W \<in> complement A (Suc 1)" unfolding perp_power_system_Suc by blast
          thus "W \<in> complement A 2" by (simp add: numeral_2_eq_2)
        qed
        thus ?thesis using sub by blast
      next
        case ur: False
        have vx: "cinner v1 x \<noteq> 0"
        proof
          assume "cinner v1 x = 0"
          hence xe: "x = cinner x' x *s x' + cinner u1 x *s u1" using e1[of x] by simp
          have "cinner x r = cnj (cinner u1 x) * cinner u1 r" by (subst xe) (simp add: cinner_plus cinner_scale_left x'r)
          hence "cinner u1 x = 0" using r(2) ur by simp
          hence "x = cinner x' x *s x'" using xe by simp
          thus False using nonparallel_sym[of x' x] nx x0 by blast
        qed
        show ?thesis
        proof (rule reduce)
          fix W assume W: "W \<in> complement A 2" "cinner x (W *v r) = 0" "cinner r (W *v x) = 0"
          have W1: "W \<in> complement A 1" using W(1) sub by blast
          have W2': "adj W \<in> complement A 2" by (rule perp_power_system_adj[OF W(1)])
          have W1': "adj W \<in> complement A 1" using W2' sub by blast
          have zero: "\<Phi> Y *v r = 0" if Y: "Y \<in> complement A 2" "cinner r (Y *v x) = 0" for Y
          proof -
            have Y1: "Y \<in> complement A 1" using Y(1) sub by blast
            have "cinner v1 (\<Phi> Y *v r) = 0" unfolding \<Phi>r[OF Y1] by (simp add: cinner_plus cinner_diff cinner_scale_right v1 f1 Y(2))
            hence "cinner x (\<Phi> Y *v r) = 0" using vx by (subst (asm) Zr[OF \<Phi>1[OF Y(1)]]) (simp add: cinner_scale_right)
            thus ?thesis using Zr[OF \<Phi>1[OF Y(1)]] by simp
          qed
          have "cinner x' (\<Phi> W *v r) = cinner x (W *v u) * cinner u1 r" "cinner u1 (\<Phi> W *v r) = - (cinner x (W *v x) * cinner u1 r)"
            unfolding \<Phi>r[OF W1] W(2,3) x'r by (simp_all add: cinner_plus cinner_diff cinner_scale_right x'x' u1 x'u1 u1x')
          moreover have "cinner x' (\<Phi> (adj W) *v r) = cnj (cinner u (W *v x)) * cinner u1 r"
            unfolding \<Phi>r[OF W1'] aW W(2,3) x'r by (simp add: cinner_plus cinner_diff cinner_scale_right x'x' u1 x'u1 u1x')
          ultimately show "cinner x (W *v x) = 0 \<and> cinner x (W *v u) = 0 \<and> cinner u (W *v x) = 0"
            using zero[OF W(1,3)] zero[OF W2'] ur W(2) by (simp add: aW)
        qed
      qed
    next
      case rx: False
      have x'r: "cinner x' r \<noteq> 0" using rx cinner_zero_flip by blast
      have t1o: "cinner r (M1 *v r) = 0" "cinner u (M1 *v r) = 0" using h1(2,3) rx cinner_zero_flip by (metis mult_eq_0_iff)+
      define \<eta> where "\<eta> = cinner x (M1 *v r)"
      have t1x: "u1 + h M1 *s v1 = \<eta> *s x" using e[of "M1 *v r"] t1o unfolding \<eta>_def t1 by simp
      have \<eta>0: "\<eta> \<noteq> 0" using t10 t1x unfolding t1 by auto
      have "cinner (\<eta> *s x) r = 0" unfolding cinner_scale_left r(2) by simp
      moreover have "cinner x' (\<eta> *s x) = 0" "cinner v1 (\<eta> *s x) = h M1"
        unfolding t1x[symmetric] by (simp_all add: cinner_plus cinner_scale_right x'u1 v1 f1)
      ultimately have xr0: "cinner x' x = 0" and vx: "cinner v1 x = h M1 / \<eta>" and ur: "cinner (u1 + h M1 *s v1) r = 0"
        using \<eta>0 unfolding t1x by (simp_all add: cinner_scale_right field_simps)
      have h10: "h M1 \<noteq> 0"
      proof
        assume h: "h M1 = 0"
        hence u1x: "u1 = \<eta> *s x" using t1x by simp
        have v1x: "cinner v1 x = 0" using vx h by simp
        have W0': "adj W0 \<in> complement A 2" "adj W0 \<in> complement A 1" using perp_power_system_adj W0(1) W01 by blast+
        have "cinner v1 (\<Phi> (adj W0) *v r) = 0" by (rule line[OF W0'(1) v1x])
        hence "cnj ?b0 * h M0 * cinner x' r = 0" unfolding \<Phi>r[OF W0'(2)] aW by (simp add: cinner_plus cinner_diff cinner_scale_right v1 f1)
        hence h0: "h M0 = 0" using W0(2) x'r by simp
        obtain M v where Mv: "M \<in> kraus_space A" "cinner x v = 0" "\<And>c. M *v v \<noteq> c *s x" using ne by blast
        have "M *v v = cinner u v *s (M *v u) + cinner r v *s (M *v r)" by (subst e[of v]) (simp add: Mv(2) matrix_vector_linear)
        also have "\<dots> = (cinner u v * c M * \<eta> + cinner r v * g M * \<eta>) *s x"
          unfolding Mu[OF Mv(1)] only[OF Mv(1)] M0i t1 h h0 by (simp add: u1x vec.scale_scale vec.scale_left_distrib vec.scale_right_distrib mult_ac)
        finally show False using Mv(3) by blast
      qed
      have v1x: "cinner v1 x \<noteq> 0" using vx h10 \<eta>0 by simp
      show ?thesis
      proof (rule reduce)
        fix W assume W: "W \<in> complement A 2" "cinner x (W *v r) = 0" "cinner r (W *v x) = 0"
        have W1: "W \<in> complement A 1" using W(1) sub by blast
        have W2': "adj W \<in> complement A 2" by (rule perp_power_system_adj[OF W(1)])
        have W1': "adj W \<in> complement A 1" using W2' sub by blast
        have zero: "\<Phi> Y *v r = 0" if Y: "Y \<in> complement A 2" "cinner r (Y *v x) = 0" for Y
        proof -
          have Y1: "Y \<in> complement A 1" using Y(1) sub by blast
          have "cinner v1 (\<Phi> Y *v r) = 0" unfolding \<Phi>r[OF Y1] by (simp add: cinner_plus cinner_diff cinner_scale_right v1 f1 Y(2))
          hence "cinner x (\<Phi> Y *v r) = 0" using v1x by (subst (asm) Zr[OF \<Phi>1[OF Y(1)]]) (simp add: cinner_scale_right)
          thus ?thesis using Zr[OF \<Phi>1[OF Y(1)]] by simp
        qed
        let ?s = "cinner x (W *v x)" and ?a = "cinner x (W *v u)" and ?a' = "cinner u (W *v x)" and ?X = "cinner x' r" and ?U = "cinner u1 r"
        have "cinner x' (\<Phi> W *v r) = ?s * ?X + ?a * ?U" "cinner u1 (\<Phi> W *v r) = ?a' * ?X - ?s * ?U"
          unfolding \<Phi>r[OF W1] W(2,3) by (simp_all add: cinner_plus cinner_diff cinner_scale_right x'x' u1 x'u1 u1x')
        hence q1: "?s * ?X + ?a * ?U = 0" "?a' * ?X - ?s * ?U = 0" unfolding zero[OF W(1,3)] by simp_all
        have "cinner u1 (\<Phi> (adj W) *v r) = cnj ?a * ?X - cnj ?s * ?U"
          unfolding \<Phi>r[OF W1'] aW W(2,3) by (simp_all add: cinner_plus cinner_diff cinner_scale_right x'x' u1 x'u1 u1x')
        hence "cnj ?a * ?X - cnj ?s * ?U = 0" using zero[OF W2'] W(2) by (simp add: aW)
        from arg_cong[OF this, of cnj] have q3: "?a * cnj ?X - ?s * cnj ?U = 0" by simp
        have pos: "?X * cnj ?X + ?U * cnj ?U \<noteq> 0" using sum_cnj_zero[of ?X ?U] x'r by blast
        have "?s * (?X * cnj ?X + ?U * cnj ?U) = (?s * ?X + ?a * ?U) * cnj ?X - ?U * (?a * cnj ?X - ?s * cnj ?U)" by (simp add: algebra_simps)
        hence s0: "?s = 0" using q1(1) q3 pos by simp
        thus "?s = 0 \<and> ?a = 0 \<and> ?a' = 0" using q1(2) q3 x'r by simp
      qed
    qed
  qed
qed

theorem rigid_powers:
  fixes A :: "'k::finite \<Rightarrow> complex ^ 3 ^ 3"
  assumes s: "splits A x" and r: "rigid A x" and d: "2 \<le> mspace.dim (complement A 3)"
  shows "complement A 2 = complement A 1 \<or> complement A 3 = complement A 2"
proof (cases "\<exists>M\<in>kraus_space A. \<exists>v. cinner x v = 0 \<and> (\<forall>c. M *v v \<noteq> c *s x)")
  case False
  thus ?thesis by (intro image_in_x_end[OF s r]) blast
next
  case ne: True
  show ?thesis
  proof (cases "\<exists>x'. pure_image A x x'")
    case False
    thus ?thesis using small_dimension_end[OF splitsD(1)[OF s] d plane_image_case[OF s r _ ne]] by blast
  next
    case True
    then obtain x' where p: "pure_image A x x'" by blast
    show ?thesis
    proof (cases "\<exists>c. x' = c *s x")
      case True thus ?thesis using image_of_x_end[OF s r] p by blast
    next
      case False
      hence nx: "\<And>c. x' \<noteq> c *s x" by blast
      show ?thesis
      proof (cases "sharp A x")
        case True thus ?thesis using sharp_powers[OF s r True p nx ne d] by blast
      next
        case False
        from not_sharp[OF s r this] obtain u where "cinner u u = 1" "cinner x u = 0" "outer x x - outer u u \<in> complement A 1" by blast
        from equal_functionals[OF s r p nx ne this d] show ?thesis .
      qed
    qed
  qed
qed

end

theory Different_Planes
  imports Two_Image_Planes
begin

section \<open>The two image planes are equal\<close>

lemma isometry_linear_part:
  fixes A :: "'k::finite \<Rightarrow> complex ^ 'd::finite ^ 'd"
  assumes p: "pure_image A p w" and ch: "channel A" and iso: "\<And>M. M \<in> kraus_space A \<Longrightarrow> cinner (M *v q) (M *v q) = cinner (M *v p) (M *v p)"
  shows "\<exists>w'. \<forall>M\<in>kraus_space A. M *v q = cinner w (M *v p) *s w'"
proof -
  obtain T where T: "T \<in> kraus_space A" "cinner w (T *v p) = 1" using pure_active[OF ch p] by blast
  have "M *v q = cinner w (M *v p) *s (T *v q)" if M: "M \<in> kraus_space A" for M
  proof -
    let ?k = "cinner w (M *v p)"
    let ?N = "M - mscale ?k T"
    have N: "?N \<in> kraus_space A" by (intro kraus_space_diff kraus_space_scale M T(1))
    have "?N *v p = cinner w (?N *v p) *s w" by (rule pure_imageD(3)[OF p N])
    moreover have "cinner w (?N *v p) = 0" by (simp add: matrix_vector_linear cinner_diff cinner_scale_right T(2))
    ultimately have "cinner (?N *v q) (?N *v q) = 0" unfolding iso[OF N] by simp
    hence "?N *v q = 0" by (simp add: cinner_self_norm)
    thus ?thesis by (simp add: matrix_vector_linear)
  qed
  thus ?thesis by blast
qed

lemma image_planes_equal:
  fixes A :: "'k::finite \<Rightarrow> complex ^ 3 ^ 3"
  assumes act: "active A" and ab: "a \<noteq> 0" "b \<noteq> 0" "\<And>c. b \<noteq> c *s a" and D: "outer a a - outer b b \<in> complement A 3"
  shows "image_of A a = image_of A b"
proof -
  note ch = activeD(1)[OF act] and irr = activeD(2)[OF act]
  have D': "outer b b - outer a a \<in> complement A 3"
    using mspace.subspace_neg[OF subspace_perp D] by simp
  obtain n m where n: "n \<noteq> 0" "m \<noteq> 0" "\<And>v. v \<in> image_of A a \<longleftrightarrow> cinner n v = 0" "\<And>v M. v \<in> image_of A a \<Longrightarrow> M \<in> kraus_space A \<Longrightarrow> cinner m (M *v v) = 0"
    using image_planes[OF act ab(1,3) D] by blast
  obtain n' m' where n': "n' \<noteq> 0" "m' \<noteq> 0" "\<And>v. v \<in> image_of A b \<longleftrightarrow> cinner n' v = 0" "\<And>v M. v \<in> image_of A b \<Longrightarrow> M \<in> kraus_space A \<Longrightarrow> cinner m' (M *v v) = 0"
    using image_planes[OF act ab(2) nonparallel_sym[OF ab(3,1)] D'] by blast
  show ?thesis
  proof (cases "\<exists>c. n' = c *s n")
    case True
    then obtain c where c: "n' = c *s n" by blast
    hence "c \<noteq> 0" using n'(1) by auto
    thus ?thesis using n(3) n'(3) unfolding c by (auto simp: cinner_scale_left)
  next
    case False
    hence nn: "\<And>c. n' \<noteq> c *s n" by blast
    obtain U :: "complex ^ 3 ^ 3" where U: "\<And>M. M \<in> kraus_space A \<Longrightarrow> U *v (M *v a) = M *v b"
      and iso: "\<And>p q. p \<in> image_of A a \<Longrightarrow> q \<in> image_of A a \<Longrightarrow> cinner (U *v p) (U *v q) = cinner p q"
      and F: "\<And>p q. p \<in> image_of A a \<Longrightarrow> q \<in> image_of A a \<Longrightarrow> outer p q - outer (U *v p) (U *v q) \<in> complement A 2"
      using image_isometry[OF ch D] by blast
    have UL: "U *v p \<in> image_of A b" if "p \<in> image_of A a" for p using that U by (auto simp: image_of_def)
    have G: "cinner (N *v (U *v q)) (M *v (U *v p)) = cinner (N *v q) (M *v p)"
      if "p \<in> image_of A a" "q \<in> image_of A a" "M \<in> kraus_space A" "N \<in> kraus_space A" for p q M N
    proof -
      have "outer p q - outer (U *v p) (U *v q) \<in> complement A 1" using F[OF that(1,2)] complement_decreasing[OF ch, of 1 2] by auto
      hence "trace (M ** (outer p q - outer (U *v p) (U *v q)) ** adj N) = 0" using that(3,4) unfolding first_complement by blast
      thus ?thesis by (simp add: trace_outer_diff)
    qed
    obtain l where l: "cinner l l = 1" "cinner n l = 0" "cinner n' l = 0" using common_perp[OF n(1) nn] by blast
    have l0: "l \<noteq> 0" using l(1) by auto
    have lL: "l \<in> image_of A a" "l \<in> image_of A b" using l(2,3) n(3) n'(3) by simp_all
    have mm: "m' \<noteq> c *s m" for c
    proof
      assume c: "m' = c *s m"
      have "c \<noteq> 0" using c n'(2) by auto
      hence ker: "cinner m (M *v v) = 0" if "v \<in> image_of A a \<or> v \<in> image_of A b" "M \<in> kraus_space A" for v M
        using that n(4) n'(4) unfolding c by (auto simp: cinner_scale_left)
      have all: "cinner m (M *v v) = 0" if M: "M \<in> kraus_space A" for v M
      proof -
        obtain w where w: "cinner n w = 0" "cinner n' w = 1"
        proof -
          let ?nn = "cinner n n"
          have nz: "?nn \<noteq> 0" using n(1) by (simp add: cinner_self_norm)
          let ?w = "n' - (cinner n n' / ?nn) *s n"
          have 1: "cinner n ?w = 0" using nz by (simp add: cinner_diff cinner_scale_right)
          have "?w \<noteq> 0" using nn by auto
          hence "cinner ?w ?w \<noteq> 0" by (simp only: cinner_self_norm) simp
          moreover have "cinner ?w ?w = cinner n' ?w - cnj (cinner n n' / ?nn) * cinner n ?w" by (simp only: cinner_diff(1) cinner_scale_left)
          ultimately have 2: "cinner n' ?w \<noteq> 0" using 1 by (simp only: mult_zero_right diff_zero) simp
          show ?thesis by (rule that[of "(1 / cinner n' ?w) *s ?w"]) (simp_all only: cinner_scale_right 1 mult_zero_right nonzero_eq_divide_eq 2 times_divide_eq_left divide_self mult_1 not_False_eq_True)
        qed
        let ?p = "cinner n' v *s w" and ?q = "v - cinner n' v *s w"
        have "?p \<in> image_of A a" using w(1) by (simp add: n(3) cinner_scale_right)
        moreover have "?q \<in> image_of A b" using w(2) by (simp add: n'(3) cinner_diff cinner_scale_right)
        ultimately have "cinner m (M *v ?p) = 0" "cinner m (M *v ?q) = 0" using ker M by blast+
        hence "cinner m (M *v ?p) + cinner m (M *v ?q) = 0" by simp
        thus ?thesis by (simp only: matrix_vector_linear cinner_diff) (simp add: algebra_simps)
      qed
      have im: "cinner m v = 0" if "v \<in> image_of A u" for u v using that all by (auto simp: image_of_def)
      have "\<exists>c. m = c *s n" by (rule parallel_normals[OF n(1)]) (rule im, subst n(3))
      moreover have "\<exists>c. m = c *s n'" by (rule parallel_normals[OF n'(1)]) (rule im, subst n'(3))
      ultimately obtain c1 c2 where "m = c1 *s n" "m = c2 *s n'" by blast
      moreover have "c2 \<noteq> 0" using calculation n(2) by auto
      ultimately have "n' = (c1 / c2) *s n" by (simp add: vec_eq_iff field_simps)
      thus False using nn by blast
    qed
    obtain l2 where l2: "cinner l2 l2 = 1" "\<And>v. cinner m v = 0 \<Longrightarrow> cinner m' v = 0 \<Longrightarrow> v = cinner l2 v *s l2" using common_perp[OF n(2) mm] by blast
    have pl: "pure_image A l l2" unfolding pure_image_def using l0 l2 n(4)[OF lL(1)] n'(4)[OF lL(2)] by blast
    let ?l = "U *v l"
    have "\<exists>w'. \<forall>M\<in>kraus_space A. M *v ?l = cinner l2 (M *v l) *s w'" by (rule isometry_linear_part[OF pl ch]) (rule G[OF lL(1) lL(1)])
    then obtain w' where w': "\<And>M. M \<in> kraus_space A \<Longrightarrow> M *v ?l = cinner l2 (M *v l) *s w'" by blast
    obtain \<theta> where \<theta>: "?l = \<theta> *s l"
    proof (rule ccontr)
      assume "\<not> thesis"
      hence np: "\<And>c. ?l \<noteq> c *s l" using that by blast
      show False
        by (rule proportional_images[OF act l0 np, where l = "\<lambda>M. cinner l2 (M *v l)" and u' = l2 and v' = w']) (simp_all add: image_functional w' pure_imageD(3)[OF pl, symmetric])
    qed
    have t1: "cnj \<theta> * \<theta> = 1" using iso[OF lL(1) lL(1)] unfolding \<theta> by (simp add: cinner_scale_left cinner_scale_right l(1) mult.commute)
    have t0: "\<theta> \<noteq> 0" using t1 by auto
    have ln: "l \<noteq> c *s n" for c by (rule orthogonal_nonparallel[OF l(2) l0])
    obtain e where e: "cinner e e = 1" "cinner n e = 0" "cinner l e = 0" "\<And>v. cinner n v = 0 \<Longrightarrow> cinner l v = 0 \<Longrightarrow> v = cinner e v *s e"
      using common_perp[OF n(1) ln] by blast
    have eL: "e \<in> image_of A a" using e(2) n(3) by simp
    let ?e = "U *v e"
    have e': "?e \<in> image_of A b" "cinner ?e ?e = 1" by (rule UL[OF eL]) (simp add: iso[OF eL eL] e(1))
    have le: "cinner l ?e = 0"
    proof -
      have "cnj \<theta> * cinner l ?e = 0" using iso[OF lL(1) eL] unfolding \<theta> cinner_scale_left e(3) .
      thus ?thesis using t0 by simp
    qed
    have npe: "?e \<noteq> c *s e" for c
    proof
      assume c: "?e = c *s e"
      have "c \<noteq> 0" using c e'(2) by auto
      hence e2: "cinner n' e = 0" using e'(1) unfolding c n'(3) by (simp add: cinner_scale_right)
      have "\<exists>k. n' = k *s n"
      proof (rule parallel_normals[OF n(1)])
        fix v assume v: "cinner n v = 0"
        let ?v = "v - cinner l v *s l"
        have "cinner n ?v = 0" "cinner l ?v = 0" by (simp_all add: cinner_diff cinner_scale_right v l)
        hence "?v = cinner e ?v *s e" by (rule e(4))
        hence "v = cinner l v *s l + cinner e ?v *s e" by (metis add.commute diff_add_cancel)
        hence "cinner n' v = cinner n' (cinner l v *s l + cinner e ?v *s e)" by simp
        thus "cinner n' v = 0" by (simp only: cinner_plus cinner_scale_right l(3) e2 mult_zero_right add_0_left)
      qed
      thus False using nn by blast
    qed
    define y where "y = e - cnj \<theta> *s ?e"
    have y0: "y \<noteq> 0"
    proof
      assume "y = 0"
      hence e3: "e = cnj \<theta> *s ?e" by (simp add: y_def)
      have "?e = \<theta> *s (cnj \<theta> *s ?e)" using t1 by (simp add: vec.scale_scale mult.commute)
      hence "?e = \<theta> *s e" using e3 by simp
      thus False using npe by blast
    qed
    have "outer e l - outer ?e ?l \<in> complement A 2" by (rule F[OF eL lL(1)])
    moreover have "outer e l - outer ?e ?l = outer y l" unfolding y_def \<theta> by (simp add: outer_def vec_eq_iff algebra_simps)
    ultimately have y2: "outer y l \<in> complement A 2" by simp
    have y1: "separated A l y" using y2 complement_decreasing[OF ch, of 1 2] separated_iff[of y l A] by (auto intro: separated_sym)
    obtain T where T: "T \<in> kraus_space A" "T *v l = l2" using pure_active[OF ch pl] pure_imageD(3)[OF pl] by (metis vec.scale_one)
    have y3: "separated A l2 (M *v y)" if M: "M \<in> kraus_space A" for M
      using kraus_space_image[of "outer y l" A 1, OF _ M T(1)] y2 separated_iff[of "M *v y" l2 A] by (simp add: sandwich_outer T(2) numeral_2_eq_2 separated_sym)
    have l20: "l2 \<noteq> 0" using l2(1) by auto
    obtain y' where py: "pure_image A y y'"
      using line_or_two[OF ch y0] reducible_from_two[OF ch l20 y3 y3] irr by blast
    obtain N where N: "N \<in> kraus_space A" "cinner y' (N *v y) = 1" using pure_active[OF ch py] by blast
    have ee: "?e = \<theta> *s (e - y)"
    proof -
      have "\<theta> *s (e - y) = (cnj \<theta> * \<theta>) *s ?e" unfolding y_def by (simp add: vec_eq_iff)
      thus ?thesis unfolding t1 by simp
    qed
    have rel: "cinner (Q *v e) (M *v y) + cinner (Q *v y) (M *v e) = cinner (Q *v y) (M *v y)" if QM: "Q \<in> kraus_space A" "M \<in> kraus_space A" for Q M
    proof -
      have "cinner (Q *v ?e) (M *v ?e) = (cnj \<theta> * \<theta>) * cinner (Q *v (e - y)) (M *v (e - y))"
        unfolding ee by (simp only: matrix_vector_linear(5) cinner_scale_left cinner_scale_right mult_ac)
      hence "cinner (Q *v (e - y)) (M *v (e - y)) = cinner (Q *v e) (M *v e)" using G[OF eL eL QM(2,1)] t1 by simp
      thus ?thesis by (simp add: matrix_vector_linear cinner_diff algebra_simps)
    qed
    define k where "k = 1 - cnj (cinner y' (N *v e))"
    have h: "cinner y' (M *v e) = k * cinner y' (M *v y)" if M: "M \<in> kraus_space A" for M
    proof -
      let ?b = "cinner y' (M *v y)"
      have Ny: "N *v y = y'" using pure_imageD(3)[OF py N(1)] N(2) by simp
      have My: "M *v y = ?b *s y'" by (rule pure_imageD(3)[OF py M])
      have "cinner (N *v e) (M *v y) = ?b * cnj (cinner y' (N *v e))" by (subst My) (simp add: cinner_scale_right cinner_commute[of "N *v e"])
      thus ?thesis using rel[OF N(1) M] unfolding Ny k_def by (simp add: algebra_simps)
    qed
    have s2: "separated A y (e - k *s y)" unfolding separated_images[OF ch py]
      by (intro ballI) (simp add: matrix_vector_linear cinner_diff cinner_scale_right h)
    have "reducible A"
    proof (rule reducible_from_two[OF ch y0 separated_sym[OF y1] s2 l0])
      fix c show "e - k *s y \<noteq> c *s l"
      proof
        assume c: "e - k *s y = c *s l"
        have "cinner l (e - k *s y) = 0" using separated_orthogonal[OF ch y1] e(3) by (simp add: cinner_diff cinner_scale_right)
        hence "c = 0" using l(1) unfolding c by (simp add: cinner_scale_right)
        hence ey: "e = k *s y" using c by simp
        have "k \<noteq> 0" using ey e(1) by auto
        hence "y = (1 / k) *s e" using quotient_scale[of y 1 y e k] ey by simp
        hence "?e = (\<theta> * (1 - 1 / k)) *s e" using ee by (simp add: vec_eq_iff algebra_simps)
        thus False using npe by blast
      qed
    qed
    thus ?thesis using irr by blast
  qed
qed

end

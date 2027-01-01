theory Phase_Systems
  imports Small_Errors
begin

section \<open>A real linear system for overlaps\<close>

lemma small_eventually:
  assumes f: "small t f" and eq: "eventually (\<lambda>n. f n = g n) sequentially"
  shows "small t g"
  unfolding small_def
  by (rule Lim_transform_eventually[OF f[unfolded small_def]]) (rule eventually_mono[OF eq], simp)

lemma half_cnj: "half_small t f \<Longrightarrow> half_small t (\<lambda>n. cnj (f n))" by (simp add: half_small_def)

lemma half_tendsto_zero:
  assumes f: "half_small t f" and t: "t \<longlonglongrightarrow> 0" "\<And>n. t n \<noteq> 0" shows "f \<longlonglongrightarrow> 0"
proof (rule tendsto_norm_zero_cancel)
  have "(\<lambda>n. (norm (f n))\<^sup>2) \<longlonglongrightarrow> 0" by (rule small_tendsto_zero[OF f[unfolded half_iff] t])
  from tendsto_real_sqrt[OF this] show "(\<lambda>n. norm (f n)) \<longlonglongrightarrow> 0" by simp
qed

lemma small_half:
  assumes f: "small t f" and l: "f \<longlonglongrightarrow> b" shows "half_small t f"
  unfolding half_iff
proof -
  obtain C where C: "\<And>n. norm (f n) \<le> C" using convergent_bound[OF l] by blast
  have "norm ((norm (f n))\<^sup>2) \<le> C * norm (f n)" for n using mult_right_mono[OF C[of n] norm_ge_zero[of "f n"]] by (simp add: power2_eq_square)
  thus "small t (\<lambda>n. (norm (f n))\<^sup>2)" by (rule small_le[OF f])
qed

text \<open>Let $a_{jl}=g_j+r_l$ have the direction $a_{jl}=\overline{a_{jl}}\,\omega_j\eta_l$, up to $o(t)$. Then
$g_j=\lambda\omega_j+\kappa$ and $r_l=\bar\lambda\eta_l-\kappa$, up to $o(t)$.\<close>

lemma phase_system_half:
  fixes g r \<omega> \<eta> :: "'k \<Rightarrow> nat \<Rightarrow> complex"
  assumes eq: "\<And>j l. j \<in> J \<Longrightarrow> l \<in> L \<Longrightarrow> small t (\<lambda>n. (g j n + r l n) - cnj (g j n + r l n) * (\<omega> j n * \<eta> l n))"
    and \<omega>: "\<And>j. j \<in> J \<Longrightarrow> \<omega> j \<longlonglongrightarrow> \<omega>' j" and \<eta>: "\<And>l. l \<in> L \<Longrightarrow> \<eta> l \<longlonglongrightarrow> \<eta>' l" and unit: "\<And>l n. l \<in> L \<Longrightarrow> cnj (\<eta> l n) * \<eta> l n = 1"
    and j: "j0 \<in> J" "j1 \<in> J" "\<omega>' j0 \<noteq> \<omega>' j1"
  defines "\<mu> \<equiv> \<lambda>n. (g j0 n - g j1 n) / (\<omega> j0 n - \<omega> j1 n)" and "\<kappa> \<equiv> \<lambda>n. cnj ((\<omega> j0 n * cnj (g j0 n) - \<omega> j1 n * cnj (g j1 n)) / (\<omega> j0 n - \<omega> j1 n))"
  assumes l: "l \<in> L"
  shows "small t (\<lambda>n. r l n - cnj (\<mu> n) * \<eta> l n + \<kappa> n)"
proof -
  let ?E = "\<lambda>j n. (g j n + r l n) - cnj (g j n + r l n) * (\<omega> j n * \<eta> l n)" and ?D = "\<lambda>n. \<omega> j0 n - \<omega> j1 n"
  have D: "?D \<longlonglongrightarrow> \<omega>' j0 - \<omega>' j1" by (intro tendsto_diff \<omega> j)
  have ne: "eventually (\<lambda>n. ?D n \<noteq> 0) sequentially" by (rule tendsto_imp_eventually_ne[OF D]) (use j in simp)
  have inv: "(\<lambda>n. cnj (\<eta> l n) * inverse (?D n)) \<longlonglongrightarrow> cnj (\<eta>' l) * inverse (\<omega>' j0 - \<omega>' j1)" by (intro tendsto_mult tendsto_cnj tendsto_inverse D \<eta> l) (use j in simp)
  have "small t (\<lambda>n. - cnj ((?E j0 n - ?E j1 n) * (cnj (\<eta> l n) * inverse (?D n))))"
    by (intro small_minus small_cnj small_mult(1)[OF _ inv] small_diff eq j l)
  thus ?thesis
  proof (rule small_eventually)
    show "eventually (\<lambda>n. - cnj ((?E j0 n - ?E j1 n) * (cnj (\<eta> l n) * inverse (?D n))) = r l n - cnj (\<mu> n) * \<eta> l n + \<kappa> n) sequentially"
      using ne
    proof (rule eventually_mono)
      fix n assume D0: "?D n \<noteq> 0"
      let ?q = "cnj (\<eta> l n)"
      have "(?E j0 n - ?E j1 n) * ?q = ?q * (g j0 n - g j1 n) - (?q * \<eta> l n) * (cnj (g j0 n + r l n) * \<omega> j0 n - cnj (g j1 n + r l n) * \<omega> j1 n)" by algebra
      also have "\<dots> = ?q * (g j0 n - g j1 n) - (\<omega> j0 n * cnj (g j0 n) - \<omega> j1 n * cnj (g j1 n)) - cnj (r l n) * ?D n"
        unfolding unit[OF l] complex_cnj_add by algebra
      finally have "(?E j0 n - ?E j1 n) * (?q * inverse (?D n)) = (?q * (g j0 n - g j1 n) - (\<omega> j0 n * cnj (g j0 n) - \<omega> j1 n * cnj (g j1 n)) - cnj (r l n) * ?D n) * inverse (?D n)"
        by (simp only: mult.assoc[symmetric])
      also have "\<dots> = ?q * \<mu> n - cnj (\<kappa> n) - cnj (r l n)"
        unfolding \<mu>_def \<kappa>_def complex_cnj_cnj divide_inverse using right_inverse[OF D0] by algebra
      finally show "- cnj ((?E j0 n - ?E j1 n) * (?q * inverse (?D n))) = r l n - cnj (\<mu> n) * \<eta> l n + \<kappa> n"
        by (simp only: complex_cnj_diff complex_cnj_mult complex_cnj_cnj) (simp add: mult.commute)
    qed
  qed
qed

theorem phase_system:
  fixes g r \<omega> \<eta> :: "'k \<Rightarrow> nat \<Rightarrow> complex"
  assumes eq: "\<And>j l. j \<in> J \<Longrightarrow> l \<in> L \<Longrightarrow> small t (\<lambda>n. (g j n + r l n) - cnj (g j n + r l n) * (\<omega> j n * \<eta> l n))"
    and \<omega>: "\<And>j. j \<in> J \<Longrightarrow> \<omega> j \<longlonglongrightarrow> \<omega>' j" and \<eta>: "\<And>l. l \<in> L \<Longrightarrow> \<eta> l \<longlonglongrightarrow> \<eta>' l"
    and unit: "\<And>j n. j \<in> J \<Longrightarrow> cnj (\<omega> j n) * \<omega> j n = 1" "\<And>l n. l \<in> L \<Longrightarrow> cnj (\<eta> l n) * \<eta> l n = 1"
    and half: "\<And>j. j \<in> J \<Longrightarrow> half_small t (g j)" "\<And>l. l \<in> L \<Longrightarrow> half_small t (r l)"
    and j: "j0 \<in> J" "j1 \<in> J" "\<omega>' j0 \<noteq> \<omega>' j1" and l: "l0 \<in> L" "l1 \<in> L" "\<eta>' l0 \<noteq> \<eta>' l1"
  shows "\<exists>\<mu> \<kappa>. half_small t \<mu> \<and> half_small t \<kappa> \<and> (\<forall>j\<in>J. small t (\<lambda>n. g j n - \<mu> n * \<omega> j n - \<kappa> n)) \<and> (\<forall>l\<in>L. small t (\<lambda>n. r l n - cnj (\<mu> n) * \<eta> l n + \<kappa> n))"
proof -
  define \<mu>1 where "\<mu>1 n = (g j0 n - g j1 n) / (\<omega> j0 n - \<omega> j1 n)" for n
  define \<kappa>1 where "\<kappa>1 n = cnj ((\<omega> j0 n * cnj (g j0 n) - \<omega> j1 n * cnj (g j1 n)) / (\<omega> j0 n - \<omega> j1 n))" for n
  define \<mu>2 where "\<mu>2 n = (r l0 n - r l1 n) / (\<eta> l0 n - \<eta> l1 n)" for n
  define \<kappa>2 where "\<kappa>2 n = cnj ((\<eta> l0 n * cnj (r l0 n) - \<eta> l1 n * cnj (r l1 n)) / (\<eta> l0 n - \<eta> l1 n))" for n
  have R: "small t (\<lambda>n. r l n - cnj (\<mu>1 n) * \<eta> l n + \<kappa>1 n)" if "l \<in> L" for l
    unfolding \<mu>1_def \<kappa>1_def by (rule phase_system_half[where J = J and L = L, OF eq \<omega> \<eta> unit(2) j that])
  have eq': "small t (\<lambda>n. (r l n + g j n) - cnj (r l n + g j n) * (\<eta> l n * \<omega> j n))" if "l \<in> L" "j \<in> J" for l j
    using eq[OF that(2,1)] by (simp only: add.commute[of "g j _"] mult.commute[of "\<omega> j _"])
  have G: "small t (\<lambda>n. g j n - cnj (\<mu>2 n) * \<omega> j n + \<kappa>2 n)" if "j \<in> J" for j
    unfolding \<mu>2_def \<kappa>2_def by (rule phase_system_half[where J = L and L = J, OF eq' \<eta> \<omega> unit(1) l that])
  have iw: "(\<lambda>n. inverse (\<omega> j0 n - \<omega> j1 n)) \<longlonglongrightarrow> inverse (\<omega>' j0 - \<omega>' j1)" by (intro tendsto_inverse tendsto_diff \<omega> j) (use j in simp)
  have D: "(\<lambda>n. \<eta> l0 n - \<eta> l1 n) \<longlonglongrightarrow> \<eta>' l0 - \<eta>' l1" by (intro tendsto_diff \<eta> l)
  have ie: "(\<lambda>n. inverse (\<eta> l0 n - \<eta> l1 n)) \<longlonglongrightarrow> inverse (\<eta>' l0 - \<eta>' l1)" by (intro tendsto_inverse D) (use l in simp)
  have ne: "eventually (\<lambda>n. \<eta> l0 n - \<eta> l1 n \<noteq> 0) sequentially" by (rule tendsto_imp_eventually_ne[OF D]) (use l in simp)
  have h1: "half_small t \<mu>1" unfolding \<mu>1_def divide_inverse mult.commute[of _ "inverse _"] by (intro half_bounded_mult[OF _ iw] half_diff half j)
  have h2: "half_small t \<kappa>1" unfolding \<kappa>1_def divide_inverse mult.commute[of _ "inverse _"]
    by (intro half_cnj half_bounded_mult[OF _ iw] half_diff half_bounded_mult[OF half_cnj \<omega>] half j)
  have dl: "small t (\<lambda>n. \<mu>2 n - cnj (\<mu>1 n))"
  proof (rule small_eventually)
    show "small t (\<lambda>n. ((r l0 n - cnj (\<mu>1 n) * \<eta> l0 n + \<kappa>1 n) - (r l1 n - cnj (\<mu>1 n) * \<eta> l1 n + \<kappa>1 n)) * inverse (\<eta> l0 n - \<eta> l1 n))"
      by (intro small_mult(1)[OF _ ie] small_diff R l)
    show "eventually (\<lambda>n. ((r l0 n - cnj (\<mu>1 n) * \<eta> l0 n + \<kappa>1 n) - (r l1 n - cnj (\<mu>1 n) * \<eta> l1 n + \<kappa>1 n)) * inverse (\<eta> l0 n - \<eta> l1 n) = \<mu>2 n - cnj (\<mu>1 n)) sequentially"
      using ne by (rule eventually_mono) (simp add: \<mu>2_def field_simps)
  qed
  have G1: "small t (\<lambda>n. g j n - \<mu>1 n * \<omega> j n + \<kappa>2 n)" if "j \<in> J" for j
  proof -
    have "small t (\<lambda>n. (g j n - cnj (\<mu>2 n) * \<omega> j n + \<kappa>2 n) + cnj (\<mu>2 n - cnj (\<mu>1 n)) * \<omega> j n)"
      by (intro small_add G that small_mult(1)[OF _ \<omega>] small_cnj dl)
    thus ?thesis by (simp add: algebra_simps)
  qed
  define \<delta> where "\<delta> n = - \<kappa>2 n - \<kappa>1 n" for n
  have \<delta>: "small t (\<lambda>n. \<delta> n - cnj (\<delta> n) * (\<omega> j0 n * \<eta> l n))" if L: "l \<in> L" for l
  proof -
    let ?a = "\<lambda>n. g j0 n + r l n" and ?s = "\<lambda>n. (g j0 n - \<mu>1 n * \<omega> j0 n + \<kappa>2 n) + (r l n - cnj (\<mu>1 n) * \<eta> l n + \<kappa>1 n)"
    have s: "small t ?s" by (intro small_add G1 R j L)
    have w: "(\<lambda>n. \<omega> j0 n * \<eta> l n) \<longlonglongrightarrow> \<omega>' j0 * \<eta>' l" by (intro tendsto_mult \<omega> \<eta> j L)
    have "small t (\<lambda>n. (?a n - cnj (?a n) * (\<omega> j0 n * \<eta> l n)) - ?s n + cnj (?s n) * (\<omega> j0 n * \<eta> l n))"
      by (intro small_add small_diff eq j L s small_mult(1)[OF small_cnj[OF s] w])
    moreover have "(?a n - cnj (?a n) * (\<omega> j0 n * \<eta> l n)) - ?s n + cnj (?s n) * (\<omega> j0 n * \<eta> l n) = \<delta> n - cnj (\<delta> n) * (\<omega> j0 n * \<eta> l n)" for n
    proof -
      define w e L1 where "w = \<omega> j0 n" and "e = \<eta> l n" and "L1 = \<mu>1 n"
      define cw ce cL where "cw = cnj w" and "ce = cnj e" and "cL = cnj L1"
      have u: "cw * w = 1" "ce * e = 1" using unit(1)[OF j(1)] unit(2)[OF L] by (simp_all add: cw_def ce_def w_def e_def)
      have "cnj (?s n) = cnj (?a n) - cL * cw - L1 * ce - cnj (\<delta> n)" by (simp add: \<delta>_def cL_def cw_def ce_def w_def e_def L1_def)
      moreover have "?s n = ?a n - L1 * w - cL * e - \<delta> n" by (simp add: \<delta>_def cL_def w_def e_def L1_def)
      ultimately show ?thesis unfolding w_def[symmetric] e_def[symmetric] using u by algebra
    qed
    ultimately show ?thesis by simp
  qed
  have d0: "small t \<delta>"
  proof -
    have "(\<lambda>n. cnj (\<omega> j0 n) * inverse (\<eta> l0 n - \<eta> l1 n)) \<longlonglongrightarrow> cnj (\<omega>' j0) * inverse (\<eta>' l0 - \<eta>' l1)" by (intro tendsto_mult tendsto_cnj \<omega> j ie)
    from small_mult(1)[OF small_diff[OF \<delta>[OF l(2)] \<delta>[OF l(1)]] this]
    have "small t (\<lambda>n. (\<delta> n - cnj (\<delta> n) * (\<omega> j0 n * \<eta> l1 n) - (\<delta> n - cnj (\<delta> n) * (\<omega> j0 n * \<eta> l0 n))) * (cnj (\<omega> j0 n) * inverse (\<eta> l0 n - \<eta> l1 n)))" .
    hence "small t (\<lambda>n. cnj (\<delta> n))"
    proof (rule small_eventually)
      show "eventually (\<lambda>n. (\<delta> n - cnj (\<delta> n) * (\<omega> j0 n * \<eta> l1 n) - (\<delta> n - cnj (\<delta> n) * (\<omega> j0 n * \<eta> l0 n))) * (cnj (\<omega> j0 n) * inverse (\<eta> l0 n - \<eta> l1 n)) = cnj (\<delta> n)) sequentially"
        using ne
      proof (rule eventually_mono)
        fix n assume h: "\<eta> l0 n - \<eta> l1 n \<noteq> 0"
        have "(\<delta> n - cnj (\<delta> n) * (\<omega> j0 n * \<eta> l1 n) - (\<delta> n - cnj (\<delta> n) * (\<omega> j0 n * \<eta> l0 n))) * (cnj (\<omega> j0 n) * inverse (\<eta> l0 n - \<eta> l1 n))
            = cnj (\<delta> n) * (cnj (\<omega> j0 n) * \<omega> j0 n) * ((\<eta> l0 n - \<eta> l1 n) * inverse (\<eta> l0 n - \<eta> l1 n))" by algebra
        thus "(\<delta> n - cnj (\<delta> n) * (\<omega> j0 n * \<eta> l1 n) - (\<delta> n - cnj (\<delta> n) * (\<omega> j0 n * \<eta> l0 n))) * (cnj (\<omega> j0 n) * inverse (\<eta> l0 n - \<eta> l1 n)) = cnj (\<delta> n)"
          unfolding unit(1)[OF j(1)] right_inverse[OF h] by simp
      qed
    qed
    from small_cnj[OF this] show ?thesis by simp
  qed
  have G2: "small t (\<lambda>n. g j n - \<mu>1 n * \<omega> j n - \<kappa>1 n)" if "j \<in> J" for j
    using small_add[OF G1[OF that] d0] by (simp add: \<delta>_def algebra_simps)
  show ?thesis by (rule exI[of _ \<mu>1], rule exI[of _ \<kappa>1]) (use h1 h2 G2 R in blast)
qed

end

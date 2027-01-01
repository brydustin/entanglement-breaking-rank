theory Prime_Power_Groups
  imports "HOL-Algebra.Sylow" "HOL-Algebra.Group_Action"
begin

section \<open>Transitive groups of prime power degree\<close>

text \<open>A nontrivial group of prime power order has a central element other than the unit.\<close>

lemma central_element:
  fixes G (structure)
  assumes G: "group G" and f: "finite (carrier G)" and p: "prime p" and o: "card (carrier G) = p ^ a" and a: "1 \<le> a"
  shows "\<exists>z\<in>carrier G. z \<noteq> \<one> \<and> (\<forall>g\<in>carrier G. g \<otimes> z = z \<otimes> g)"
proof (rule ccontr)
  assume n: "\<not> ?thesis"
  interpret group G by (rule G)
  let ?\<phi> = "\<lambda>g. \<lambda>h\<in>carrier G. g \<otimes> h \<otimes> (inv g)"
  interpret A: group_action G "carrier G" ?\<phi> by (rule action_by_conjugation)
  have orb1: "orbit G ?\<phi> \<one> = {\<one>}" unfolding orbit_def by (auto intro!: exI[of _ "\<one>"])
  have self: "x \<in> orbit G ?\<phi> x" if "x \<in> carrier G" for x using A.orbit_refl[OF that] .
  have d: "p dvd card (orbit G ?\<phi> x)" if x: "x \<in> carrier G" "x \<noteq> \<one>" for x
  proof -
    have "p ^ a = card (orbit G ?\<phi> x) * card (stabilizer G ?\<phi> x)" using A.orbit_stabilizer_theorem[OF x(1)] unfolding order_def o by (rule sym)
    hence "card (orbit G ?\<phi> x) dvd p ^ a" by (rule dvdI)
    then obtain i where i: "card (orbit G ?\<phi> x) = p ^ i" using divides_primepow_nat[OF p] by blast
    have "i \<noteq> 0"
    proof
      assume "i = 0"
      hence "card (orbit G ?\<phi> x) = 1" using i by simp
      then obtain y where y: "orbit G ?\<phi> x = {y}" by (rule card_1_singletonE)
      have s: "orbit G ?\<phi> x = {x}" using self[OF x(1)] unfolding y by simp
      have "g \<otimes> x = x \<otimes> g" if g: "g \<in> carrier G" for g
      proof -
        have "g \<otimes> x \<otimes> inv g \<in> orbit G ?\<phi> x" unfolding orbit_def using g x(1) by force
        hence "g \<otimes> x \<otimes> inv g = x" unfolding s by simp
        thus ?thesis using g x(1) by (metis inv_solve_right m_closed)
      qed
      thus False using n x by blast
    qed
    thus ?thesis unfolding i by simp
  qed
  let ?C = "orbits G (carrier G) ?\<phi> - {{\<one>}}"
  have P: "partition (carrier G) (orbits G (carrier G) ?\<phi>)" by (rule A.orbit_partition)
  have U: "\<Union>?C = carrier G - {\<one>}"
  proof (intro equalityI subsetI)
    fix x assume "x \<in> \<Union>?C"
    then obtain B where B: "B \<in> orbits G (carrier G) ?\<phi>" "B \<noteq> {\<one>}" "x \<in> B" by blast
    have xc: "x \<in> carrier G" using P B unfolding partition_def by blast
    moreover have "x \<noteq> \<one>"
    proof
      assume "x = \<one>"
      moreover have "{\<one>} \<in> orbits G (carrier G) ?\<phi>" using orb1 unfolding orbits_def by blast
      ultimately show False using P B one_closed unfolding partition_def by blast
    qed
    ultimately show "x \<in> carrier G - {\<one>}" by blast
  next
    fix x assume x: "x \<in> carrier G - {\<one>}"
    hence "orbit G ?\<phi> x \<in> orbits G (carrier G) ?\<phi>" unfolding orbits_def by blast
    moreover have "orbit G ?\<phi> x \<noteq> {\<one>}" using self[of x] x by blast
    ultimately show "x \<in> \<Union>?C" using self[of x] x by blast
  qed
  have "p dvd card (\<Union>?C)"
  proof (rule dvd_partition)
    show "finite (\<Union>?C)" unfolding U using f by simp
    show "\<forall>c\<in>?C. p dvd card c"
    proof
      fix c assume c: "c \<in> ?C"
      then obtain x where x: "x \<in> carrier G" "c = orbit G ?\<phi> x" unfolding orbits_def by blast
      have "x \<noteq> \<one>" using c x orb1 by auto
      thus "p dvd card c" unfolding x(2) by (rule d[OF x(1)])
    qed
    show "\<forall>c1\<in>?C. \<forall>c2\<in>?C. c1 \<noteq> c2 \<longrightarrow> c1 \<inter> c2 = {}" using P unfolding partition_def by blast
  qed
  moreover have "card (carrier G) = card (carrier G - {\<one>}) + 1" using card_Suc_Diff1[OF f one_closed] by simp
  moreover have "p dvd card (carrier G)" unfolding o using a by (simp add: dvd_power)
  ultimately have "p dvd 1" unfolding U by (metis dvd_add_right_iff)
  thus False using p by simp
qed

text \<open>Groups of maps of a finite type, given as sets.\<close>

definition map_group :: "('n \<Rightarrow> 'n) set \<Rightarrow> bool" where
  "map_group G \<longleftrightarrow> id \<in> G \<and> (\<forall>f\<in>G. \<forall>g\<in>G. f \<circ> g \<in> G) \<and> (\<forall>f\<in>G. \<exists>g\<in>G. g \<circ> f = id \<and> f \<circ> g = id)"

abbreviation "map_monoid G \<equiv> \<lparr>carrier = G, monoid.mult = (\<circ>), one = id\<rparr>"

lemma group_map_monoid: "map_group G \<Longrightarrow> group (map_monoid G)"
  by (rule groupI) (auto simp: map_group_def comp_assoc)

lemma map_group_count:
  fixes G :: "('n \<Rightarrow> 'n) set"
  assumes G: "map_group G"
  shows "card {f x | f. f \<in> G} * card {f \<in> G. f x = x} = card G"
proof -
  have b: "f \<in> Bij UNIV" if f: "f \<in> G" for f
  proof -
    have "\<exists>g\<in>G. g \<circ> f = id \<and> f \<circ> g = id" using G f unfolding map_group_def by blast
    then obtain g where "g \<circ> f = id" "f \<circ> g = id" by blast
    hence "bij f" by (rule o_bij)
    thus ?thesis unfolding Bij_def by simp
  qed
  interpret A: group_action "map_monoid G" UNIV "\<lambda>f. f"
    unfolding group_action_def group_hom_def group_hom_axioms_def hom_def
    using group_map_monoid[OF G] group_BijGroup[of UNIV] b by (auto simp: BijGroup_def compose_def fun_eq_iff)
  show ?thesis using A.orbit_stabilizer_theorem[of x] by (simp add: orbit_def stabilizer_def order_def)
qed

theorem transitive_prime_power_group:
  fixes G :: "('n::finite \<Rightarrow> 'n) set"
  assumes G: "map_group G" and t: "\<And>j k. \<exists>f\<in>G. f j = k" and p: "prime p" and n: "card (UNIV :: 'n set) = p ^ n" "1 \<le> n"
  shows "\<exists>P\<subseteq>G. map_group P \<and> (\<forall>j k. \<exists>f\<in>P. f j = k) \<and> (\<exists>z\<in>P. z \<noteq> id \<and> (\<forall>g\<in>P. g \<circ> z = z \<circ> g))"
proof -
  note grp = group_map_monoid[OF G]
  have G0: "card G \<noteq> 0" using G unfolding map_group_def by auto
  define a where "a = multiplicity p (card G)"
  obtain m where m: "card G = p ^ a * m" "\<not> p dvd m"
    using multiplicity_decompose'[of "card G" p] G0 p unfolding a_def by (metis not_prime_unit)
  obtain P where P: "subgroup P (map_monoid G)" "card P = p ^ a"
    using sylow_thm[OF p grp, of a m] m(1) by (auto simp: order_def)
  have PG: "P \<subseteq> G" using subgroup.subset[OF P(1)] by simp
  have Pm: "map_group P"
    unfolding map_group_def
  proof (intro conjI ballI)
    show "id \<in> P" using subgroup.one_closed[OF P(1)] by simp
    show "f \<circ> g \<in> P" if "f \<in> P" "g \<in> P" for f g using subgroup.m_closed[OF P(1) that] by simp
    fix f assume f: "f \<in> P"
    hence fG: "f \<in> carrier (map_monoid G)" using PG by auto
    have "m_inv (map_monoid G) f \<in> P" by (rule subgroup.m_inv_closed[OF P(1) f])
    moreover have "m_inv (map_monoid G) f \<circ> f = id" "f \<circ> m_inv (map_monoid G) f = id"
      using group.l_inv[OF grp fG] group.r_inv[OF grp fG] by simp_all
    ultimately show "\<exists>g\<in>P. g \<circ> f = id \<and> f \<circ> g = id" by blast
  qed
  have tr: "{f x | f. f \<in> P} = UNIV" for x
  proof -
    let ?O = "{f x | f. f \<in> P}" and ?H = "{f \<in> P. f x = x}" and ?K = "{f \<in> G. f x = x}"
    have cG: "p ^ n * card ?K = p ^ a * m"
    proof -
      have "k \<in> {f x | f. f \<in> G}" for k using t[of x k] by blast
      hence "{f x | f. f \<in> G} = UNIV" by blast
      thus ?thesis using map_group_count[OF G, of x] unfolding m(1) n(1)[symmetric] by simp
    qed
    have cP: "card ?O * card ?H = p ^ a" using map_group_count[OF Pm, of x] unfolding P(2) .
    have K: "map_group ?K"
      unfolding map_group_def
    proof (intro conjI ballI)
      show "id \<in> ?K" using G unfolding map_group_def by simp
      show "f \<circ> g \<in> ?K" if "f \<in> ?K" "g \<in> ?K" for f g using G that unfolding map_group_def by simp
      fix f assume f: "f \<in> ?K"
      then obtain g where g: "g \<in> G" "g \<circ> f = id" "f \<circ> g = id" using G unfolding map_group_def by blast
      have "g x = x" using f fun_cong[OF g(2), of x] by simp
      thus "\<exists>g\<in>?K. g \<circ> f = id \<and> f \<circ> g = id" using g by blast
    qed
    have "subgroup ?H (map_monoid ?K)"
    proof (rule group.subgroupI[OF group_map_monoid[OF K]])
      show "?H \<subseteq> carrier (map_monoid ?K)" using PG by auto
      show "?H \<noteq> {}" using Pm unfolding map_group_def by auto
      show "f \<otimes>\<^bsub>map_monoid ?K\<^esub> g \<in> ?H" if "f \<in> ?H" "g \<in> ?H" for f g using Pm that unfolding map_group_def by simp
      fix f assume f: "f \<in> ?H"
      hence fK: "f \<in> carrier (map_monoid ?K)" using PG by auto
      obtain g where g: "g \<in> P" "g \<circ> f = id" "f \<circ> g = id" using Pm f unfolding map_group_def by blast
      have gx: "g x = x" using f fun_cong[OF g(2), of x] by simp
      have "m_inv (map_monoid ?K) f = g"
        using group.inv_equality[OF group_map_monoid[OF K], of g f] g gx fK PG by auto
      thus "m_inv (map_monoid ?K) f \<in> ?H" using g gx by simp
    qed
    hence "card (rcosets\<^bsub>map_monoid ?K\<^esub> ?H) * card ?H = card ?K" using group.lagrange[OF group_map_monoid[OF K], of ?H] unfolding order_def partial_object.select_convs by blast
    hence "card ?H dvd card ?K" by (intro dvdI[of _ _ "card (rcosets\<^bsub>map_monoid ?K\<^esub> ?H)"]) (simp only: mult.commute)
    have "card ?O dvd p ^ a" by (rule dvdI[OF cP[symmetric]])
    then obtain j where j: "card ?O = p ^ j" using divides_primepow_nat[OF p] by blast
    obtain c where c: "card ?K = card ?H * c" using \<open>card ?H dvd card ?K\<close> by (rule dvdE)
    have "p ^ j * (p ^ a * m) = p ^ n * ((p ^ j * card ?H) * c)" unfolding cG[symmetric] c by (simp only: mult_ac)
    also have "p ^ j * card ?H = p ^ a" using cP unfolding j .
    finally have "p ^ j * (p ^ a * m) = p ^ n * p ^ a * c" by (simp only: mult.assoc)
    hence "p ^ n * p ^ a dvd p ^ j * (p ^ a * m)" by (rule dvdI)
    hence "p ^ a * p ^ n dvd p ^ a * (p ^ j * m)" by (simp only: mult_ac)
    hence "p ^ n dvd p ^ j * m" using p by (simp add: prime_gt_0_nat)
    moreover have "coprime (p ^ n) m" using m(2) p by (simp add: prime_imp_coprime)
    ultimately have "p ^ n dvd p ^ j" by (simp add: coprime_dvd_mult_left_iff)
    hence "card (UNIV :: 'n set) \<le> card ?O" unfolding n(1) j using p by (intro dvd_imp_le) (simp_all add: prime_gt_0_nat)
    thus ?thesis by (intro card_seteq) simp_all
  qed
  have "1 \<le> a"
  proof (rule ccontr)
    assume "\<not> 1 \<le> a"
    hence "card P = 1" using P(2) by simp
    moreover have "card {f x | f. f \<in> P} \<le> card P" for x
      using card_image_le[of P "\<lambda>f. f x"] by (simp add: setcompr_eq_image)
    ultimately have "p ^ n \<le> 1" unfolding tr n(1)[symmetric] by metis
    moreover have "1 < p ^ n" using p n(2) by (intro one_less_power) (use prime_gt_1_nat[OF p] in auto)
    ultimately show False by simp
  qed
  then obtain z where "z \<in> P" "z \<noteq> id" "\<forall>g\<in>P. g \<circ> z = z \<circ> g"
    using central_element[OF group_map_monoid[OF Pm] _ p, of a] P(2) by auto
  moreover have "\<exists>f\<in>P. f j = k" for j k
  proof -
    have "k \<in> {f j | f. f \<in> P}" unfolding tr by simp
    thus ?thesis by blast
  qed
  ultimately show ?thesis using PG Pm by blast
qed

end

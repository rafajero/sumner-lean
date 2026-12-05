# Rodada 82 · Quando é preciso mover três vértices do núcleo

A conjectura de Sumner pede que todo torneio de ordem $2n-2$ contenha cada árvore orientada de ordem $n\ge2$. Estudamos a etapa residual H3. A rodada prova um critério de ganho para uma cadeia com um pai móvel, um critério de desempate e um limite para reparos locais. Há uma instância de H3 em que, a partir de uma colocação com uma folha faltando, o mínimo de imagens do núcleo que uma imersão completa precisa mudar é **três**. O teorema de existência para H3 e a conjectura permanecem abertos. [Alvo principal](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture) · [H3](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture.R1.H3.R1.H3) · [Rodada 81](../81/README.md)

## 1. Cadeia que desloca um pai com uma folha

Para uma família finita de listas de candidatos, escreva $r$ para o máximo de folhas que podem receber destinos distintos. O maior conjunto por inclusão $J^*$ entre aqueles que maximizam a deficiência $|J|-|N(J)|$ existe pela R81. Suas posições críticas são $F=N(J^*)$. Considere uma cadeia que libera $x$, ocupa uma posição antes livre $z$ e pode deslocar o pai de uma única folha $a$. Os pais das outras folhas ficam fixos. No conjunto atualizado de vagas, forme o quadro $O$ com as listas dessas outras folhas e a linha de $a$ vazia. Seja $A$ a lista de $a$ pela nova imagem de seu pai. As listas respeitam a orientação de cada folha.

A cadeia permite uma imersão parcial com $k$ folhas exatamente quando todas as arestas finais do núcleo são legais e vale

$$
k\le r(O)\quad\text{ou}\quad \big(k=r(O)+1\ \text{ e }\ A\setminus F(O)\ne\varnothing\big).
$$

O resultado admite redistribuir as folhas. Na R81, a cadeia $1\to2\to12$ libera a posição 1 para uma folha do pai 8. As outras sete folhas podem ser atendidas evitando 29, 30 e 31. A folha do pai deslocado tem exatamente essas três opções. A enumeração dá $F(O)=\{1,9,10,11\}$. Em Lean provamos diretamente a condição necessária aqui, que as três opções escapam de $F(O)$. [Critério para uma linha](Sumner_SingleRow.lean) · [Critério da cadeia e da imersão parcial](Sumner_OneParentChain.lean) · [Verificação do exemplo](Sumner_ChainWitness.lean)

## 3. Desempate no máximo global

Entre núcleos legais que maximizam o posto, escolhemos um que minimize $|J^*|$. Se todas as listas de candidatos crescem por inclusão e o posto se mantém, o novo $J^*$ está contido no anterior. A inclusão é estrita **se e somente se** uma folha do antigo $J^*$ passa a ver uma posição fora de sua antiga vizinhança $F$. Se uma única linha vazia passa a oferecer exclusivamente posições de $F$, tanto o posto quanto o próprio conjunto $J^*$ se conservam.

Nos quatro torneios da R80, respectivamente 21, 20, 42 e 0 movimentos isolados preservam o posto e reduzem $|J^*|$ a partir das colocações iniciais. No torneio da R81 são zero. Na nova instância, $J^*=\{0,1,5,6\}$ na numeração das folhas e nenhum dos 27 movimentos de uma imagem ou dos 177 de duas ganha posto ou reduz o conjunto a posto igual. Os dois torneios da R81 e da R82 têm posto máximo global oito, pois exibimos cópias completas. Permanece aberto deduzir de H3 a existência de uma melhora a partir de um hipotético máximo global deficiente. [Teoremas de desempate](Sumner_HallTiebreak.lean) · [Enumeração independente](verify_moves.py)

## 2. Todos os 36 pares da R81

Fixamos sete das nove imagens e exigimos que as duas restantes mudem. Cada célula dá o número de colocações do núcleo que admitem **oito folhas**, seguido do número total de colocações legais com esse par. Cada colocação conta uma vez independentemente de quantas atribuições das folhas admita.

| Primeiro rótulo / segundo | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 | 0/7 | 0/3 | 0/0 | 0/19 | 0/0 | 0/0 | 0/0 | 0/3 |
| 1 | — | **17/20** | 0/0 | 0/19 | 0/0 | 0/2 | 0/0 | 0/5 |
| 2 | — | — | **148/148** | 0/57 | 0/0 | 0/0 | 0/0 | 0/10 |
| 3 | — | — | — | 0/0 | 0/0 | 0/0 | 0/0 | 0/0 |
| 4 | — | — | — | — | 0/3 | 0/0 | 0/0 | 0/57 |
| 5 | — | — | — | — | — | **148/148** | 0/0 | 0/0 |
| 6 | — | — | — | — | — | — | 0/0 | 0/0 |
| 7 | — | — | — | — | — | — | — | 0/6 |

A soma é **313 de 507**. Nos 17 casos do par $(1,2)$ as quatro folhas de saída dos pais 0 e 8 precisam usar a posição liberada 1 e todas permanecem em $C=\{0,1,7,8,9,10,11\}$. Nas 148 colocações de cada um dos pares $(2,3)$ e $(5,6)$, nenhuma posição de $C$ foi liberada e pelo menos uma dessas quatro folhas precisa sair de $C$. O teorema `old_pair_iff` caracteriza exatamente os três pares admitidos para imersões da árvore completa. As multiplicidades e os dois modos de preencher as folhas vêm da enumeração. [Certificação das listas de candidatos](Sumner_PairCandidates.lean) · [Limite de Hall](Sumner_PairCensus.lean) · [Classificação](Sumner_MoveMinimum.lean)

## 4. Um exemplo de H3 com mínimo três

Mantemos a árvore orientada de 17 vértices da R77, com nove rótulos no núcleo e oito folhas. No torneio da R81 passamos a orientar $4\to v$ para todo $12\le v\le31$ e $3\to12$, conservando as demais arestas. A tabela de orientações reconstruída em Python coincide com a definição em Lean. O vértice 0 tem grau de saída 4. Os triângulos dirigidos disjuntos em $\{0,5,2\}$ e $\{1,3,4\}$ certificam uma entrada em todo corte próprio após excluir até um vértice. Com a certificação da árvore na R77, isso verifica as hipóteses de H3. [Perfil da árvore](../77/Sumner_DoubleProfile.lean) · [Perfil, cortes e imersão do novo torneio](Sumner_ThreeMoveHost.lean)

No núcleo inicial $i\mapsto i$ cabem sete folhas. Para toda recolocação legal que fixa sete ou mais das nove imagens, a união das vagas disponíveis para as quatro folhas de saída dos pais 0 e 8 tem cardinal no máximo três. Este é um limite de Hall que vale mesmo permitindo mover os próprios pais. O núcleo $(0,1,12,13,2,5,6,7,8)$ atinge oito com destinos das folhas $(10,9,14,29,4,11,3,15)$. Assim, o mínimo **três** é atingido pelos rótulos 2, 3 e 4. Foram formalizadas tanto a necessidade para toda imersão completa quanto a suficiência por uma imersão explícita. [Limite inferior e mínimo atingido](Sumner_MoveMinimum.lean)

A enumeração dos 84 trios encontra apenas dois suportes que admitem oito folhas, $(2,3,4)$ e $(4,5,6)$. Cada um admite 1.514 colocações completas do núcleo. Em 190 delas são liberadas duas posições inicialmente ocupadas, e nas outras 1.324 são liberadas três.

| Restrições adicionais no novo torneio | Verificação finita |
|---|---|
| Pais das extremidades 0 e 8 fixos, no máximo um dos pais 2 e 6 móvel, no máximo uma posição inicialmente ocupada liberada | Entre 9 colocações com o mesmo conjunto de posições e 1.004 com uma vaga trocada, nenhuma aumenta o posto ou diminui $\lvert J^*\rvert$ a posto igual. A enumeração permite ciclos adicionais inteiros. Em 580 casos o grupo de quatro folhas passa a ver quatro vagas, mas o posto é sete e $\lvert J^*\rvert=5$. |
| Mesma restrição aos pais, duas posições liberadas | A cópia acima libera 3 e 4, ocupa 12 e 13, e move só o pai 2 entre os quatro pais. Duas vagas são necessárias e suficientes nesta classe. |
| Todos os quatro pais fixos, com liberdade total para os demais rótulos | Há 74 colocações legais, 32 de posto seis e 42 de posto sete. |
| Pais livres, exatamente uma posição liberada | O mínimo de imagens alteradas sobe para cinco. Nenhum dos trios vencedores libera só uma posição, e a enumeração excluiu as 466 colocações de quatro mudanças com essa restrição. Há um testemunho explícito de cinco mudanças em Lean, liberando 4 e ocupando 12. |

A pergunta anterior sobre um exemplo que permita uma cópia com **todos** os pais fixos, mas exija trocar duas vagas, continua aberta. O resultado novo permite deslocar o pai de uma folha. A próxima meta é provar o critério para liberar duas posições com esse único pai móvel e aplicá-lo aos rótulos 2, 3 e 4. Para o problema geral, o obstáculo permanece demonstrar a existência de um movimento sob as hipóteses de H3.

## Verificação e referências

Os oito módulos foram recompilados no Lean 4.8.0 do projeto. A auditoria com `#print axioms` dos 29 teoremas públicos encontrou somente `propext`, `Classical.choice` e `Quot.sound`, sem `sorryAx` ou axiomas introduzidos pelo projeto. O kernel revalidou 111 declarações. O programa em Python reconstruiu o torneio, verificou as orientações, conferiu as cópias, enumerou as colocações descritas e testou o posto e os conjuntos deficientes. [Auditoria](Sumner_Audit82.lean) · [Revalidação](Sumner_Replay82.lean) · [Enumeração](verify_moves.py) · [Log completo](verification.log)

A comparação usou o registro público do problema principal e de H3, os resultados do repositório nas rodadas 73, 77, 78, 80 e 81, o teorema finito de Hall na Mathlib e os resultados publicados sobre Sumner para árvores suficientemente grandes. A busca nas contribuições do projeto localizou limites relacionados, incluindo o inferior e o de $3n-3$. O uso do emparelhamento de Hall é clássico. As contribuições aqui são o critério especificado para a cadeia e o desempate, as classificações concretas e o mínimo três no exemplo de H3. [Hall finito na Mathlib](https://github.com/leanprover-community/mathlib4/blob/v4.8.0/Mathlib/Combinatorics/Hall/Finite.lean) · [Kühn–Mycroft–Osthus](https://doi.org/10.1112/plms/pdq035) · [Limite inferior](https://github.com/google-deepmind/formal-conjectures/pull/7934) · [Limite de El Sahili](https://github.com/google-deepmind/formal-conjectures/pull/8376) · [Cadeias com pais fixos](../73/README.md) · [Blocos de folhas](../78/README.md)

Com Lean 4.8.0 e o cache do projeto, reproduza com

```sh
python rodadas/34/verify.py rodadas/82 --cached
python rodadas/82/verify_moves.py
```

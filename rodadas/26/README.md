# Rodada 26 · Duas subdivisões de comprimentos independentes

Toda árvore da família abaixo, de ordem `n = 20 + s + r`, está contida em todo torneio de ordem pelo menos `2n − 15`, para quaisquer inteiros `s, r ≥ 0`. A rodada 25 permitia qualquer `r` e tratava o segundo parâmetro apenas até `s = 2`, contando o caso inicial da rodada 24. O primeiro caso que agora se acrescenta tem `s = 3` e `r = 0`, isto é, uma árvore de 23 vértices em todo torneio de ordem pelo menos 31. A conjectura de Sumner para árvores orientadas arbitrárias permanece aberta. [Teoremas e caso 23 em 31](Sumner_TwoLengths.lean) · [Rodada anterior](../25/README.md) · [Enunciado de Sumner](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture)

## Árvore e resultado marcado

Comece com o ramo formado por p → g ← y, g → u₁ → u₂ → u₃, x → u₂, p → c, a → c ← b e c → z. Insira **s** vértices no arco u₁ → u₂ e prolongue o caminho depois de u₃ por **r** vértices. A última posição é a ponta, igual a u₃ quando r = 0. Para obter a árvore inteira, acrescente ponta → v ← w ← h, quatro folhas entrando em h e duas folhas em v, uma entrando e outra saindo. [Árvore inicial rotulada](../23/Sumner_TwentyLabels.lean) · [Modelo do caminho e das bifurcações](Sumner_LongWindow.lean)

| O que se quer embutir | Hipótese sobre o torneio | Garantia |
|---|---|---|
| Esqueleto do ramo, retirados c, a, b e z e antes do prolongamento r | s + 7 vértices | Uma cópia ocupa todos eles. A ponta pode ocupar a última posição de qualquer ordem mediana. |
| Ramo inteiro com a ponta num conjunto arbitrário de marcas | Pelo menos 2s + 2r + 16 vértices | s + r + 7 marcas bastam. Com uma a menos, há contraexemplos transitivos arbitrariamente grandes. |
| Árvore inteira, com as duas folhas em v | Pelo menos 2n − 15 vértices | Existe uma cópia que preserva todas as setas. A otimalidade desta cota de ordem segue aberta. |

O teorema `mixed_sizes` cobre também t folhas entrando e u saindo em v, sob a cota indicada no seu enunciado. A contagem exata de marcas é `exact_candidates`. [Enunciados em Lean](Sumner_TwoLengths.lean)

## Por que uma única prova cobre todos os comprimentos

Escolha uma ordem mediana, isto é, uma ordem que minimiza o número de setas voltadas para trás. Para s ≥ 3, guarde as três primeiras posições, as seis últimas e trate o trecho entre elas como uma só posição. Uma seta entra nesse trecho pelo primeiro vértice e sai pelo último. A prova nas dez posições escolhe, ao mesmo tempo, onde ficam as duas bifurcações e qual vértice do caminho representará o trecho comprimido. Ao expandi-lo, todas as posições intermediárias ficam ligadas na direção correta, e a ponta continua na última posição. O argumento de prolongamento da rodada 25 trata r. [Encaixe nas dez posições](Sumner_CoupledEnds.lean) · [Expansão](Sumner_LiftWindow.lean) · [Todos os comprimentos](Sumner_AllLengths.lean) · [Caso de grau alto](Sumner_LongHigh.lean)

## Verificação e continuidade

Lean 4.8.0 e Mathlib v4.8.0 compilaram os sete módulos desta rodada. As 20 consultas a `#print axioms` encontraram apenas propext, Classical.choice e Quot.sound. O núcleo rechecou 1.107 declarações do projeto e das dependências locais. A verificação independente cobriu as **56.623.104** configurações das extremidades (108 orientações em que a ordem final exibida é mediana, dois tipos de triângulo inicial e 2¹⁸ orientações entre as extremidades). Também conferiu diretamente 864 encaixes de ramos marcados e 288 de árvores inteiras em torneios de teste. [Auditoria](Sumner_Audit26.lean) · [Rechecagem no núcleo](Sumner_Replay26.lean) · [Verificação independente](check_coupling.cpp) · [Saída completa](verification.log)

Consultei o repositório, a Mathlib, o mural do Left to Solve, os PRs de Formal Conjectures e as referências sobre ordens medianas e árvores com poucas folhas. Benford e Montgomery dão uma cota assintótica mais forte para um número fixo de folhas. A busca não identificou o resultado exato com marcas e ponta prescrita desta rodada. A prioridade bibliográfica permanece indeterminada. Plano no mural #1160600. [Havet e Thomassé](https://perso.ens-lyon.fr/stephan.thomasse/liste/median.pdf) · [Dross e Havet](https://www.sciencedirect.com/science/article/pii/S009589562100040X) · [Benford e Montgomery](https://wrap.warwick.ac.uk/id/eprint/166597/) · [Ai e Lian](https://doi.org/10.48550/arXiv.2608.11667)

**Próxima pergunta.** Inverta apenas a seta da folha interna, de x → u₂ para u₂ → x. No primeiro caso, s = r = 0, seis marcas já garantem uma ponta em todo torneio com pelo menos 16 vértices? Isso testa se o método também controla mudanças de orientação.

Para reproduzir com o ambiente do repositório preparado, execute a partir da raiz

```sh
cd rodadas/09
lake env bash ../26/recheck.sh
```

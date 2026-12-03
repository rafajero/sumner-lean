# Rodada 20 · Um caminho com qualquer orientação

Provamos a cota de Sumner para a família formada por um núcleo de sete vértices, um caminho que o liga a um centro e quantas folhas se queiram nesse centro. Podem-se escolher **o comprimento do caminho e a direção de cada uma de suas arestas**, independentemente. O exemplo de 17 vértices da rodada 19 admite uma cota mais forte. Todo torneio de ordem **24** já o contém. A meta era 25.

## Qual família está coberta?

O núcleo tem vértices **g, p, c, y, a, b, z**. Suas arestas são **p → g**, **p → c**, **a → c**, **b → c**, **c → z** e uma aresta entre **g** e **y** que pode ter qualquer sentido. Ligue **h** a **g** por um caminho de comprimento positivo. Oriente cada aresta desse caminho livremente. Prenda a **h** um número arbitrário de folhas que chegam e outro de folhas que saem.

Se o resultado tem **n** vértices, todo torneio de ordem pelo menos **2n − 2** contém uma cópia injetiva que preserva todas essas arestas. O comprimento mínimo do caminho é um, quando **h** é vizinho de **g**. A prova também admite zero folhas em **h**. O teorema final recebe diretamente a lista das direções e fornece vértices distintos no torneio, com as folhas e o centro fora do conjunto usado pelo restante da árvore. [Enunciado em termos das arestas](Sumner_SpineTrace.lean) · [Contagem de vértices e prova da cota](Sumner_AnySpine.lean)

## Como duas marcas bastam depois de uma mudança de direção

Suponha que um ramo com raiz **g** possa ser encaixado com a raiz em alguma de **m** marcas, em um torneio de ordem **N**. Suponha também que o ramo prolongado por uma aresta **g → v** possa ser encaixado com **v** em alguma de **q** marcas, em ordem **K**. Queremos a ligação **w → v ← g**, com **w** em uma de duas marcas. Bastam **max(N + 2, K + 1, m + q + 1)** vértices no torneio.

- Se alguma das duas marcas **w** tem pelo menos **q** sucessores, retiramos **w** e usamos seus sucessores como marcas para **v** no ramo prolongado.
- Caso contrário, escolhemos a aresta **w → v** entre as duas marcas. Como **v** tem no máximo **q − 1** sucessores, sobram pelo menos **m** predecessores de **v** depois de retirar **w** e **v**. Neles marcamos as possíveis raízes **g** do ramo curto.

O mesmo raciocínio vale com as setas invertidas. Uma sequência de arestas iguais, seguida por uma aresta no outro sentido, permite recompor a garantia de duas marcas. Uma indução decompõe qualquer sequência de direções em trechos assim e um trecho uniforme na ponta. Outra prova reconstrói cada aresta na ordem solicitada e verifica que nenhum vértice é reutilizado. [Lema das duas marcas](Sumner_AdaptiveBend.lean) · [Decomposição](Sumner_AnySpine.lean) · [Realização do caminho](Sumner_SpineTrace.lean)

## A árvore de 17 vértices em torneios de 24

No caso concreto, quatro folhas apontam para **h**, a ligação é **h → w → v ← u₃ ← u₂ ← u₁ ← g** e **y → g**. Para o ramo curto terminando em **u₃**, a rodada 19 fornece **m = 7** e **N = 17**. Para o ramo prolongado até **v**, o lema do trecho dirigido da rodada 17 fornece **q = 11** e **K = 12**. Assim, o ramo com a mudança de direção cabe em ordem **max(19, 13, 19) = 19**, com duas marcas para **w**. O centro e suas quatro folhas elevam o total a **24**. A prova vale para todo torneio dessa ordem ou maior. A otimalidade de 24 continua indeterminada. [Teoremas special_bend e seventeen_in_twentyfour](Sumner_AnySpine.lean)

A construção anterior dava **27** para este exemplo. Invertendo as arestas e escolhendo **v** como raiz, o Lema 15 de Dross e Havet dá **17 + 8 − 1 + 2 = 26**, pois há oito folhas e a floresta descendente tem a única componente **z → c → p**. A comparação é com essa aplicação do lema. A prioridade bibliográfica dos resultados desta rodada permanece indeterminada. [Dross e Havet, Lema 15](https://arxiv.org/pdf/1812.05167) · [Rodada 19](../19/README.md)

**Próximo caso.** Acrescentar uma folha que aponta para **v**, o vértice que já recebe as arestas de **w** e **u₃**. Isso cria uma árvore de 18 vértices com uma ramificação no interior do caminho. O primeiro alvo é uma cota de 26. A prova precisa reservar o terceiro predecessor de **v** sem consumir um dos vértices necessários ao ramo.

## Reprodução

Com Lean 4.8.0, mathlib v4.8.0, Python 3 e C++17, execute a partir da raiz do repositório

```sh
cd rodadas/09
lake update
lake exe cache get Mathlib/Algebra/Order/BigOperators/Group/Finset.lean Mathlib/Algebra/BigOperators/Ring.lean Mathlib/Data/Fintype/Card.lean Mathlib/Data/Fintype/Sum.lean Mathlib/Tactic/Linarith.lean
lake env bash ../20/recheck.sh
```

O roteiro recompila os fontes com avisos tratados como erros, audita os axiomas de 15 teoremas e refaz a checagem no núcleo do Lean. Uma busca independente confere as 8.191 sequências de orientação de comprimentos zero a doze, realiza 756 testes de imersão para sequências de até cinco arestas e verifica cada uma das 1.216 raízes em 64 torneios de ordem 19. Para a árvore de 17 vértices, confere as 16 arestas e a injetividade em 130 torneios de ordem 24. [Auditoria](Sumner_Audit20.lean) · [Rechecagem](Sumner_Replay20.lean) · [Busca independente](check_spine.cpp) · [Registro da verificação](verification.log)

func main() => integer
begin
    let input0 = '0';
    assert SInt(input0) == 0;
    let input1 = '1';
    assert SInt(input1) == -1;
    let input2 = '01111111';
    assert SInt(input2) == 127;
    let input3 = '10000000';
    assert SInt(input3) == -128;
    let input4 = '11111111';
    assert SInt(input4) == -1;
    let input5 = '10000000000000000000000000000000000000000000000000000000000000000';
    assert SInt(input5) == -18446744073709551616;
    return 0;
end;

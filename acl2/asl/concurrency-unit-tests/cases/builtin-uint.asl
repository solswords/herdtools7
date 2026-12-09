func main() => integer
begin
    let input0 = '';
    assert UInt(input0) == 0;
    let input1 = '0';
    assert UInt(input1) == 0;
    let input2 = '1';
    assert UInt(input2) == 1;
    let input3 = '10000000';
    assert UInt(input3) == 128;
    let input4 = '11111111111111111111111111111111111111111111111111111111111111111';
    assert UInt(input4) == 36893488147419103231;
    return 0;
end;
